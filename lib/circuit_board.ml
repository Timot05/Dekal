(* A board, written as code, as any part is: a function builds it, in the frame and
   the feature it is called in, and what it gives back is the board as a solid.

     let blink () =
       Board.make "blink" (Board.rect 30. 20.) (fun () ->
           Board.part "J1" ~at:(5., 12.) (Footprint.header 2);
           Board.part "R1" ~at:(14., 12.) Footprint.r0603;
           Board.net "VCC" [ "J1.1"; "R1.1" ];
           Board.on "VCC" (fun () -> Board.trace [ Board.pin "J1.1"; Board.pin "R1.1" ]))

   Inside the function everything is made on the board that is being built, and where
   the kernel's own words put it:

   - A place is x and y of the frame it is written in. A part, a trace, a via made
     inside Graph.within, or a feature with a frame, is there in the board's plane; a
     frame turned over (half a turn about x or y) is the board's back, so a part is put
     on the back by its frame, and what was written for the front is on the back there.
   - Copper is of the net it is made in ([on]) and on the layer it is made in
     ([layer]), unless it says otherwise. Copper of no net is of the net of what it is
     joined to end to end: the pad a trace starts on, the trace a via is at the end of.
   - What is made in a feature is that feature's, as a solid's faces are.
   - Copper made once and wanted in several places is made in [each]: once, in
     coordinates of its own, and there in each frame, as a part's copies are
     (Graph.repeated). Its traces take their nets from the pads they end on in each.

   A pin is a part's name and a pad's number, "R1.2". What the nets say is what is
   meant; what the copper does is checked against it (Check). The board's copper, its
   checks and what is made from it are in the board's own plane, x and y with y up and
   the front seen from above: the solid is the plate, in its place in the model. *)
module S = Sketch
module G = Graph
open Circuit_copper

type part = { name : string; footprint : Circuit_footprint.t; at : float * float; turn : float; back : bool; colour : (float * float * float) option  (** its body's, where it is to be other than dark *); feature : int  (** the feature it was put in *) }

(* An area in the board's own plane: its field and the curves its edge may be made of. *)
type placed = { field : G.t; spans : S.span list; lo : float * float; hi : float * float }

(* A net poured over what is left of a side ([pour]): within an area if it says one, so
   far from copper of other nets, from the board's edge, from holes; out of the areas kept
   free of fill; with a relief round each pad of its net that has a plated hole, a ring
   cleared and four spokes across it; and its islands that reach no copper of its net
   dropped or kept. *)
type fill = {
  net : string;
  side : side;
  within : placed option;
  clearance : float option;  (** none: the board's own *)
  margin : float;  (** from the board's edge and its openings *)
  relief : (float * float) option;  (** the ring cleared round a pad, and a spoke's width *)
  islands : bool;  (** keep those that reach no copper of its net *)
}

type keep = Fill | Copper

type t = {
  name : string;
  outline : S.t;
  layers : side list;  (** its layers of copper, from the front to the back *)
  clearance : float;  (** the least there may be between copper of two nets *)
  edge : float;  (** and between copper and the board's edge, or an opening in it *)
  mutable parts : part list;
  mutable nets : (string * string list) list;
  mutable copper : piece list;  (** traces and vias *)
  mutable added : piece list;  (** more of them, the last first: a board has thousands, each put before the rest *)
  mutable cut : S.t list;  (** openings cut through it, inside its outline *)
  mutable frame : Frame.t;  (** where its plane is in the model it goes with: its front is z = 0 there *)
  mutable scope : int;  (** the copied shape it was built inside (Graph.scope), which its frame is in *)
  feature : int;  (** the feature it was built in: taken out of the model, the board is out with it *)
  mutable thickness : float;
  mutable drilled : ((float * float) * float) list;  (** vias' holes: where, and how wide *)
  mutable pours : fill list;
  mutable keeps : (keep * side list * placed) list;  (** areas kept free: of fill, or of all copper *)
  mutable clears : (side * (float * float) * float) list;  (** round openings in the areas of copper on a side: where, and their radius *)
  mutable drawn : (sheet * piece) list;
      (** what is drawn over its two faces that is not copper, the last first: where the mask is open besides at the
          pads, the silkscreen, paste besides the pads'. Each a piece as copper is, of no net, on the front or the back *)
  mask : float;  (** how far the mask is open round a pad *)
  coat : (float * float * float) option;
      (** the mask's colour, where the board's picture is to show the mask: copper under it is then seen through it,
          and only the pads bare. The plate is the design's to paint the same. *)
  mutable waiting : (int * Frame.t * (Frame.t -> unit)) list;
      (** what was made inside [each]: the scope it was made in, the frame it was made in there, and how it is made
          once that frame is known in the board's plane *)
}

(* The outline of a plain board, w by h, a corner at the origin. *)
let rect w h = S.polygon ~name:(fun i -> List.nth [ "bottom edge"; "right edge"; "top edge"; "left edge" ] i) [ (0., 0.); (w, 0.); (w, h); (0., h) ]

(* A plain board from one corner to the one across. *)
let polygon_box (x0, y0) (x1, y1) = S.polygon ~name:(fun i -> List.nth [ "bottom edge"; "right edge"; "top edge"; "left edge" ] i) [ (x0, y0); (x1, y0); (x1, y1); (x0, y1) ]

(* The same with its corners rounded to r. *)
let rounded_rect w h r =
  S.(
    start (r, 0.) |> line "bottom edge" (w -. r, 0.) |> arc "corner 1" ~centre:(w -. r, r) (w, r) |> line "right edge" (w, h -. r) |> arc "corner 2" ~centre:(w -. r, h -. r) (w -. r, h)
    |> line "top edge" (r, h) |> arc "corner 3" ~centre:(r, h -. r) (0., h -. r) |> line "left edge" (0., r) |> arc "corner 4" ~centre:(r, r) (r, 0.) |> close)

(* ---- The board being built ---- *)

let building : t option ref = ref None
let net_now = ref ""
let side_now = ref Front
let board () = match !building with Some b -> b | None -> failwith "no board is being built: copper, parts and nets are made inside Board.make"

(* Copper made inside is of this net, unless it says its own. *)
let on net build =
  let was = !net_now in
  net_now := net;
  Fun.protect ~finally:(fun () -> net_now := was) build

(* Copper made inside is on this layer, unless it says its own. *)
let layer side build =
  let was = !side_now in
  side_now := side;
  Fun.protect ~finally:(fun () -> side_now := was) build

(* ---- A frame in the board's plane ---- *)

(* A frame as it lies in the board's plane: where it takes a place, how it turns a
   direction, whether it is the board seen from the back, and whether it turns the
   plane itself over (a mirror image, or the back: either, and not both). A frame that
   is out of the plane is refused: copper is flat. *)
type plane = { at : float * float -> float * float; way : float -> float;  (** an angle in degrees, as it comes out *) back : bool; mirror : bool }

let plane b (f : Frame.t) =
  let small v = Float.abs v < 1e-9 in
  if not (small f.r.(2).(0) && small f.r.(2).(1) && small f.r.(0).(2) && small f.r.(1).(2) && Float.abs f.t.(2) < 1e-6) then
    failwith (Printf.sprintf "%s: copper and parts are in the board's plane, and this is made in a frame that is out of it" b.name);
  let at (x, y) = ((f.r.(0).(0) *. x) +. (f.r.(0).(1) *. y) +. f.t.(0), (f.r.(1).(0) *. x) +. (f.r.(1).(1) *. y) +. f.t.(1)) in
  let way degrees =
    let a = degrees *. Float.pi /. 180. in
    Float.atan2 ((f.r.(1).(0) *. cos a) +. (f.r.(1).(1) *. sin a)) ((f.r.(0).(0) *. cos a) +. (f.r.(0).(1) *. sin a)) *. 180. /. Float.pi
  in
  { at; way; back = f.r.(2).(2) < 0.; mirror = (f.r.(0).(0) *. f.r.(1).(1)) -. (f.r.(0).(1) *. f.r.(1).(0)) < 0. }

(* A layer as it is from the board's other side: the back for the front, and the inner
   ones counted from the other end. *)
let turned_over b side =
  let n = List.length b.layers in
  match List.find_index (( = ) side) b.layers with Some i -> List.nth b.layers (n - 1 - i) | None -> side

(* What is made now: at once, in the frame it is written in, where that is the board's
   own scope; inside [each], when the board is done and each frame of it is known. *)
let made_here b make =
  if !G.scope = b.scope then make (Frame.compose (Frame.inverse b.frame) !G.ambient)
  else
    (* made later, as of the feature it was written in *)
    let feature = !G.current in
    let later frame = let now = !G.current in G.current := feature; Fun.protect ~finally:(fun () -> G.current := now) (fun () -> make frame) in
    b.waiting <- (!G.scope, !G.ambient, later) :: b.waiting

(* [build], made once, there in each of [frames]. *)
let each frames build = ignore (G.repeated frames build)

(* ---- Parts and nets ---- *)

(* The frame that turns the board over about its y: the back, seen from the back. *)
let over = Frame.rotate (0., 1., 0.) 180.

(* A part, by its footprint, where the frame it is made in is; [at] and [turn] (degrees)
   move and turn it from there, and [back] turns it over onto the back. *)
let part ?(at = (0., 0.)) ?(turn = 0.) ?(back = false) ?colour name (footprint : Circuit_footprint.t) =
  let b = board () and feature = !G.current in
  let own = Frame.chain ([ Frame.translate (fst at, snd at, 0.); Frame.rotate (0., 0., 1.) turn ] @ if back then [ over ] else []) in
  if !G.scope <> b.scope then failwith (Printf.sprintf "%s: the part %s is put inside Board.each, where it would be there under one name in every frame: put parts each by its name" b.name name);
  let p = plane b (Frame.chain [ Frame.inverse b.frame; !G.ambient; own ]) in
  if p.mirror && not p.back then failwith (Printf.sprintf "%s: the part %s is put in a mirror image of the board's plane: a part is turned over onto the back (~back:true), not mirrored" b.name name);
  if List.exists (fun (p : part) -> p.name = name) b.parts then failwith (Printf.sprintf "%s: there are two parts called %s" b.name name);
  (* on the back it is seen from the front as in a mirror: what it is turned by is how its x lies, the other way *)
  let turn = if p.back then p.way 180. else p.way 0. in
  b.parts <- { name; footprint; at = p.at (0., 0.); turn; back = p.back; colour; feature } :: b.parts

(* Where a pad of a part is on the board, and how it is turned. A part on the back is
   seen from the front as in a mirror. *)
let placed (p : part) (pad : Circuit_footprint.pad) =
  let x, y = pad.at in
  (turned (if p.back then (-.x, y) else (x, y)) p.turn ++ p.at, (if p.back then -.pad.turn else pad.turn) +. p.turn)

let pad_of b pin =
  match String.rindex_opt pin '.' with
  | None -> failwith (Printf.sprintf "%s: a pin is a part and a pad, as R1.2: %S is not" b.name pin)
  | Some i -> (
      let part = String.sub pin 0 i and number = String.sub pin (i + 1) (String.length pin - i - 1) in
      match List.find_opt (fun (p : part) -> p.name = part) b.parts with
      | None -> failwith (Printf.sprintf "%s: there is no part %s (for the pin %s)" b.name part pin)
      | Some p -> (
          match List.find_opt (fun (d : Circuit_footprint.pad) -> d.number = number) p.footprint.pads with
          | None -> failwith (Printf.sprintf "%s: %s (%s) has no pad %s" b.name part p.footprint.name number)
          | Some d -> (p, d)))

(* Where a pin is on the board, in the board's own plane. *)
let pin_of b name = let p, d = pad_of b name in fst (placed p d)

(* Where a pin is, in the frame this is asked in: a place for a trace written there. *)
let pin name =
  let b = board () in
  if !G.scope <> b.scope then failwith (Printf.sprintf "%s: where %s is cannot be said inside Board.each, which is in every frame at once: a trace there ends on a pad by being drawn to where the pad is" b.name name);
  let x, y = pin_of b name in
  let back = Frame.apply (Frame.chain [ Frame.inverse !G.ambient; b.frame ]) [| x; y; 0. |] in
  (back.(0), back.(1))

(* The pins that are to be joined, under a name. *)
let net name pins =
  let b = board () in
  List.iter (fun pin -> ignore (pad_of b pin)) pins;
  b.nets <- (name, pins) :: b.nets

let net_of b pin = Option.value ~default:"" (List.find_map (fun (name, pins) -> if List.mem pin pins then Some name else None) b.nets)

(* The same for many pins: every pin's net, looked up at once. *)
let nets_of b =
  let by_pin = Hashtbl.create 1024 in
  List.iter (fun (name, pins) -> List.iter (fun pin -> if not (Hashtbl.mem by_pin pin) then Hashtbl.replace by_pin pin name) pins) (List.rev b.nets);
  fun pin -> Option.value ~default:"" (Hashtbl.find_opt by_pin pin)

(* ---- Copper ---- *)

let add b pieces = b.added <- List.rev_append pieces b.added
let side_of b (p : plane) side = if p.back then turned_over b side else side

(* A trace through places, of a width. Of no net, it is of the net of the pad it starts
   or ends on ([settled]). *)
let trace ?net ?side ?(width = 0.25) points =
  let b = board () and net = Option.value ~default:!net_now net and side = Option.value ~default:!side_now side in
  made_here b (fun f -> let p = plane b f in add b (Circuit_copper.trace ~net ~side:(side_of b p side) ~width (List.map p.at points)))

(* Copper of any closed outline, as it is drawn: an electrode, a shield, a pad that is
   no rectangle; with [holes], openings cut out of it, each a loop inside the outline (a
   round one is Sketch.circle). What it is called is for the reports. It is drawn in the
   board's own plane, whatever frame this is in. *)
let copper ?net ?side ?(holes = []) what outline =
  let b = board () and net = Option.value ~default:!net_now net and side = Option.value ~default:!side_now side in
  add b [ piece ~holes what ~net [ side ] (Circuit_copper.drawn outline) ]

(* ---- Copper as an area ---- *)

(* A span as it lies in the board's plane. *)
let span_in (p : plane) (s : S.span) = { s with a = p.at s.a; b = p.at s.b; arc = Option.map (fun (c, ccw) -> (p.at c, if p.mirror then not ccw else ccw)) s.arc }

(* What of a span is within a box: a line cut to it; an arc kept whole where its box
   meets it, else left out. *)
let clipped ((lx, ly), (hx, hy)) (s : S.span) =
  match s.arc with
  | Some (c, _) ->
      let r = S.radius s in
      if fst c +. r < lx || fst c -. r > hx || snd c +. r < ly || snd c -. r > hy then None else Some s
  | None ->
      let (ax, ay), (bx, by) = (s.a, s.b) in
      let dx = bx -. ax and dy = by -. ay in
      let t0 = ref 0. and t1 = ref 1. and out = ref false in
      List.iter
        (fun (q, d) ->
          if Float.abs d < 1e-15 then (if q < 0. then out := true)
          else
            let t = q /. d in
            if d < 0. then t0 := Float.max !t0 t else t1 := Float.min !t1 t)
        [ (ax -. lx, -.dx); (hx -. ax, dx); (ay -. ly, -.dy); (hy -. ay, dy) ];
      if !out || !t0 >= !t1 then None else Some { s with a = (ax +. (!t0 *. dx), ay +. (!t0 *. dy)); b = (ax +. (!t1 *. dx), ay +. (!t1 *. dy)) }

(* The box an area is in, within the board's (and a millimetre round it): the cells that
   are inside it or on its edge, the board's box cut in four again and again where the
   field says a cell may be either. An area with nothing in the board's box is an empty
   box at its middle. *)
let box_of_field b field =
  let points = List.concat_map S.points (Array.to_list b.outline) in
  let lx = List.fold_left (fun m (x, _) -> Float.min m x) infinity points -. 1. and hx = List.fold_left (fun m (x, _) -> Float.max m x) neg_infinity points +. 1. in
  let ly = List.fold_left (fun m (_, y) -> Float.min m y) infinity points -. 1. and hy = List.fold_left (fun m (_, y) -> Float.max m y) neg_infinity points +. 1. in
  let p = Prog.compile field in
  let c = Prog.ctx p and whole = Prog.whole p in
  let value x y = Prog.value p c whole [| x; y; 0. |] in
  let lip = Float.max 1. (field : G.t).lip and jump = (field : G.t).jump in
  let blo = ref (infinity, infinity) and bhi = ref (neg_infinity, neg_infinity) in
  let take x0 y0 x1 y1 = blo := (Float.min (fst !blo) x0, Float.min (snd !blo) y0); bhi := (Float.max (fst !bhi) x1, Float.max (snd !bhi) y1) in
  let rec go x0 y0 x1 y1 depth =
    let mx = 0.5 *. (x0 +. x1) and my = 0.5 *. (y0 +. y1) in
    let reach = (lip *. 0.5 *. sqrt (((x1 -. x0) ** 2.) +. ((y1 -. y0) ** 2.))) +. jump in
    let v = value mx my in
    if v > reach then ()
    else if v < -.reach || depth = 0 then take x0 y0 x1 y1
    (* a cell already within the box found adds nothing to it *)
    else if x0 >= fst !blo && y0 >= snd !blo && x1 <= fst !bhi && y1 <= snd !bhi then ()
    else begin
      go x0 y0 mx my (depth - 1);
      go mx y0 x1 my (depth - 1);
      go x0 my mx y1 (depth - 1);
      go mx my x1 y1 (depth - 1)
    end
  in
  go lx ly hx hy 10;
  if fst !blo > fst !bhi then (let m = (0.5 *. (lx +. hx), 0.5 *. (ly +. hy)) in (m, m)) else (!blo, !bhi)

(* An area put into the board's plane from the frame [f] it was written in. *)
let place_area b f (area : Circuit_area.t) =
  let p = plane b f in
  let field = Circuit_copper.flat (fun () -> G.place f area.field) in
  let (lx, ly), (hx, hy) = box_of_field b field in
  let room = 1e-3 in
  let lo = (lx -. room, ly -. room) and hi = (hx +. room, hy +. room) in
  (p, { field; spans = List.filter_map (fun s -> clipped (lo, hi) (span_in p s)) area.edge; lo; hi })

(* An area as copper (Circuit_area), of the net and on the layer in force, where the
   frame it is written in is: an electrode, a plane of a shape of its own. *)
let region ?net ?side what (area : Circuit_area.t) =
  let b = board () and net = Option.value ~default:!net_now net and side = Option.value ~default:!side_now side in
  made_here b (fun f ->
      let p, a = place_area b f area in
      let form = { outline = Some (Array.of_list a.spans); lo = a.lo; hi = a.hi; shape = Any } in
      add b [ { (piece what ~net [ side_of b p side ] form) with region = Some a.field } ])

(* An area kept free ([Fill]: of the pours and planes; [Copper]: of every kind of copper,
   which the fills keep out of too) on the layers said, or the layer in force; written
   where the frame it is written in is. *)
let keep_out ?(what = Fill) ?sides (area : Circuit_area.t) =
  let b = board () and sides = Option.value ~default:[ !side_now ] sides in
  made_here b (fun f -> let p, a = place_area b f area in b.keeps <- (what, List.map (side_of b p) sides, a) :: b.keeps)

(* A round opening cut out of whatever area of copper ([region]) is on a side there, where
   the frame it is written in is: a light's window in an electrode. Not out of a pad or a
   trace. *)
let clear ?side ~radius at =
  let b = board () and side = Option.value ~default:!side_now side in
  made_here b (fun f -> let p = plane b f in b.clears <- (side_of b p side, p.at at, radius) :: b.clears)

(* The openings cut out of the areas of copper they are in. *)
let cleared b =
  if b.clears <> [] then begin
    let near = Hashtbl.create 1024 and cell = 2. in
    let square (x, y) = (int_of_float (Float.floor (x /. cell)), int_of_float (Float.floor (y /. cell))) in
    List.iter (fun ((_, at, _) as c) -> Hashtbl.add near (square at) c) b.clears;
    b.added <-
      List.map
        (fun (p : piece) ->
          match p.region with
          | None -> p
          | Some field ->
              let (lx, ly), (hx, hy) = (p.lo, p.hi) in
              let i0, j0 = square (lx -. cell, ly -. cell) and i1, j1 = square (hx +. cell, hy +. cell) in
              let mine = ref [] in
              for i = i0 to i1 do
                for j = j0 to j1 do
                  List.iter (fun ((side, (x, y), r) as c) -> if List.mem side p.on && x +. r >= lx && x -. r <= hx && y +. r >= ly && y -. r <= hy then mine := c :: !mine) (Hashtbl.find_all near (i, j))
                done
              done;
              if !mine = [] then p
              else
                let field = Circuit_copper.flat (fun () -> List.fold_left (fun f (_, at, r) -> G.subtract f (Solid.cylinder "opening" at r)) field (List.rev !mine)) in
                let edge = Array.concat [ Option.value ~default:[||] p.outline; Array.of_list (List.concat_map (fun (_, at, r) -> Circuit_area.circle_spans at r) (List.rev !mine)) ] in
                { p with region = Some field; outline = Some edge })
        b.added
  end

(* A trace along a circle about [centre]: from the angle [from], in degrees
   counter-clockwise from the x axis, on through [sweep] degrees, the other way round
   below zero; 360 is the whole circle. In stretches of a third of a turn at most, each
   over the next where they join. *)
let arc ?net ?side ?(width = 0.25) ~centre ~radius from sweep =
  let b = board () and net = Option.value ~default:!net_now net and side = Option.value ~default:!side_now side in
  made_here b (fun f ->
      let p = plane b f in
      let n = max 1 (int_of_float (Float.ceil (Float.abs sweep /. 120.))) in
      let at t = let a = t *. Float.pi /. 180. in p.at (fst centre +. (radius *. cos a), snd centre +. (radius *. sin a)) in
      add b
        (List.init n (fun k ->
             let s = from +. (sweep *. float_of_int k /. float_of_int n) and e = from +. (sweep *. float_of_int (k + 1) /. float_of_int n) in
             piece (Printf.sprintf "%s trace, an arc" (if net = "" then "a" else net)) ~net [ side_of b p side ] (band (at s) (at (0.5 *. (s +. e))) (at e) (0.5 *. width)))))

let via ?net ?(diameter = 0.6) ?(drill = 0.3) at =
  let b = board () and net = Option.value ~default:!net_now net in
  made_here b (fun f ->
      let at = (plane b f).at at in
      add b [ Circuit_copper.via ~net ~diameter ~through:b.layers at ];
      b.drilled <- (at, drill) :: b.drilled)

(* A hole with no copper, for a screw: all copper keeps clear of it. *)
let hole ?(diameter = 2.2) at =
  let b = board () in
  made_here b (fun f ->
      let at = (plane b f).at at in
      add b [ piece ~bare:true (Printf.sprintf "the hole at (%g, %g)" (fst at) (snd at)) ~net:"" b.layers (disc at (0.5 *. diameter)) ];
      b.drilled <- (at, diameter) :: b.drilled)

(* An opening cut through the board, inside its outline: an outline of its own, in the
   board's own plane. *)
let opening loop = let b = board () in b.cut <- b.cut @ [ loop ]

(* ---- What is not copper ---- *)

(* Over the board's two faces lie the solder mask, the silkscreen and the paste
   (Circuit_copper.sheet). The mask is open round every pad, and paste is on every pad
   that has no hole, without a word said; what is drawn here is besides that: more of
   the mask open (a window, a word left bare), the silkscreen's ink, more paste. It is
   drawn as copper is: in the frame it is written in, on the front unless the frame is
   turned over or it says the back, and once for several frames inside [each]. *)
let face_of b (p : plane) side =
  let side = Option.value ~default:(match !side_now with Back -> Back | _ -> Front) side in
  if side <> Front && side <> Back then failwith (Printf.sprintf "%s: the mask, the silkscreen and the paste are on the front or the back" b.name);
  if p.back then (if side = Front then Back else Front) else side

let draw b sheet side what forms = b.drawn <- List.rev_append (List.map (fun form -> (sheet, piece what ~net:"" [ side ] form)) forms) b.drawn

(* A line through places, of a width; a single place is a round dot that wide. *)
let stroke sheet ?side ?(width = 0.15) points =
  let b = board () in
  made_here b (fun f ->
      let p = plane b f in
      let at = List.map p.at points in
      let rec stretches = function a :: (c :: _ as rest) -> stadium a c (0.5 *. width) :: stretches rest | _ -> [] in
      draw b sheet (face_of b p side) (sheet_said sheet ^ ", a line") (match at with [ only ] -> [ disc only (0.5 *. width) ] | _ -> stretches at))

(* A round of a radius. *)
let dot sheet ?side ~radius at =
  let b = board () in
  made_here b (fun f -> let p = plane b f in draw b sheet (face_of b p side) (sheet_said sheet ^ ", a round") [ disc (p.at at) radius ])

(* Any closed outline, as it is drawn, in the board's own plane whatever frame this is in. *)
let area sheet ?(side = Front) outline = let b = board () in draw b sheet side (sheet_said sheet ^ ", an area") [ Circuit_copper.drawn outline ]

(* A word, in strokes (Circuit_font): its capitals [size] high, its middle at [at], along
   the x of the frame it is written in. Written for the back, or in a frame turned over,
   it reads from the back. [width]: the pen's, 0.15 of the size unless said. *)
let text ?(sheet = Silk) ?side ?(size = 1.) ?width at word =
  let width = Option.value ~default:(0.15 *. size) width in
  (* said for the back, it is written as in a mirror, to read from there *)
  let way = if Option.value ~default:!side_now side = Back then -1. else 1. in
  List.iter (fun line -> stroke sheet ?side ~width (List.map (fun (x, y) -> ((way *. x) +. fst at, y +. snd at)) line)) (Circuit_font.strokes ~size word)

(* The same as copper: a word of traces, of a net or of none. *)
let lettering ?net ?side ?(size = 1.) ?width at word =
  let width = Option.value ~default:(0.15 *. size) width in
  let net = Some (Option.value ~default:!net_now net) and way = if Option.value ~default:!side_now side = Back then -1. else 1. in
  List.iter
    (fun line ->
      let line = List.map (fun (x, y) -> ((way *. x) +. fst at, y +. snd at)) line in
      (* a dot is a trace from a place to itself *)
      trace ?net ?side ~width (match line with [ only ] -> [ only; only ] | more -> more))
    (Circuit_font.strokes ~size word)

(* A net poured over what is left of a side (Pour): all of it, or [within] an area
   written where the frame it is written in is. [clearance]: what it keeps from copper of
   other nets, the board's unless said; [edge]: from the board's edge and openings;
   [relief]: a ring of that gap cleared round each pad of its net with a plated hole, and
   four spokes of that width across it; [islands]: keep what reaches no copper of its
   net, which is otherwise dropped. *)
let pour ?net ?side ?(edge = 0.3) ?clearance ?within ?relief ?(islands = false) () =
  let b = board () and net = Option.value ~default:!net_now net in
  let side = match side with Some s -> s | None -> if !side_now = Front && within = None then Back else !side_now in
  let add within side = b.pours <- b.pours @ [ { net; side; within; clearance; margin = edge; relief; islands } ] in
  match within with
  | None -> add None side
  | Some area -> made_here b (fun f -> let p, a = place_area b f area in add (Some a) (side_of b p side))

(* The pads, each a piece of copper on its pin's net. *)
let pads b =
  let net_of = nets_of b in
  List.concat_map
    (fun (p : part) ->
      List.map
        (fun (d : Circuit_footprint.pad) ->
          let at, turn = placed p d and w, h = d.size in
          let shape =
            match d.shape with
            | Circle -> disc at (0.5 *. w)
            | Rect -> rounded at w h 0. turn
            | Oval -> rounded at w h (0.5 *. Float.min w h) turn
            | Roundrect k -> rounded at w h (k *. Float.min w h) turn
          in
          let pin = p.name ^ "." ^ d.number in
          (* a hole with no copper in it is a hole, as a bare one is: of no net *)
          if not d.plated then piece ~bare:true pin ~net:"" b.layers (disc at (0.5 *. if d.drill > 0. then d.drill else Float.min w h))
          else piece pin ~net:(net_of pin) (if d.through then b.layers else [ (if p.back then Back else Front) ]) shape)
        p.footprint.pads)
    (List.rev b.parts)

(* What is drawn on a sheet over a side, besides what the pads say of it. *)
let drawings b sheet side = List.rev (List.filter_map (fun (s, (p : piece)) -> if s = sheet && p.on = [ side ] then Some p else None) b.drawn)

(* All its copper. *)
let pieces b = pads b @ b.copper @ List.rev b.added

(* Every hole: the vias', and those of the pads that go through. *)
let holes b =
  b.drilled
  @ List.concat_map (fun (p : part) -> List.filter_map (fun (d : Circuit_footprint.pad) -> if d.through && d.drill > 0. then Some (fst (placed p d), d.drill) else None) p.footprint.pads) b.parts

(* The pads of a net with a plated hole through the board: those a fill of the net
   relieves, each with its four spokes (a disc's along the board's axes, a rectangle's
   along its sides), as far out as the pad reaches and the gap past it. *)
let relieved b net (gap, spoke) =
  let net_of = nets_of b in
  List.concat_map
    (fun (p : part) ->
      List.filter_map
        (fun (d : Circuit_footprint.pad) ->
          let pin = p.name ^ "." ^ d.number in
          if d.through && d.plated && d.drill > 0. && net_of pin = net then begin
            let at, turn = placed p d and w, h = d.size in
            let pad = List.find (fun (q : piece) -> q.what = pin) (pads b) in
            let turn = match d.shape with Circle -> 0. | _ -> turn in
            let spokes =
              List.map
                (fun k ->
                  let reach = (if k mod 2 = 0 then 0.5 *. w else 0.5 *. h) +. gap and a = (turn +. (90. *. float_of_int k)) *. Float.pi /. 180. in
                  piece (pin ^ " spoke") ~net [] (stadium at (fst at +. (reach *. cos a), snd at +. (reach *. sin a)) (0.5 *. spoke)))
                [ 0; 1; 2; 3 ]
            in
            Some (pad, spokes)
          end
          else None)
        p.footprint.pads)
    b.parts

(* Its pours, each worked out against the rest of its copper. *)
let poured b =
  List.map
    (fun (f : fill) ->
      let keeps = List.filter_map (fun (_, sides, (a : placed)) -> if List.mem f.side sides then Some (a.field, a.lo, a.hi) else None) b.keeps in
      Circuit_pour.fill ~outline:b.outline ~cuts:b.cut ~pieces:(pieces b) ~holes:(holes b) ~net:f.net ~side:f.side ~clearance:(Option.value ~default:b.clearance f.clearance) ~edge:f.margin
        ?within:(Option.map (fun (a : placed) -> (a.field, a.lo, a.hi)) f.within)
        ~keeps
        ~relief:(match f.relief with Some (gap, spoke) -> List.map (fun (pad, spokes) -> (pad, spokes, gap)) (relieved b f.net (gap, spoke)) | None -> [])
        ~islands:f.islands ())
    b.pours

(* The boards built while a model was built, latest first: they go with what the
   model's program writes (Emit), so a command that has the model has its boards. *)
let made : t list ref = ref []

(* How far inside the board a place is: from its outline and from every opening in it,
   the nearest; below zero outside. For copper that is laid as far as the edge allows. *)
let inside b =
  let read loop = let p = Prog.compile (flat (fun () -> S.field loop)) in let c = Prog.ctx p and whole = Prog.whole p in fun (x, y) -> Prog.value p c whole [| x; y; 0. |] in
  let outline = read b.outline and cuts = List.map read b.cut in
  fun at -> List.fold_left (fun least cut -> Float.min least (cut at)) (-.outline at) cuts

(* A board done: what was made inside [each] is made in each of its frames, and copper
   of no net is given the net of what it is joined to end to end. *)
let settled b =
  List.iter (fun (scope, local, make) -> List.iter (fun frame -> make (Frame.chain [ Frame.inverse b.frame; frame; local ])) (G.sits_in ~outer:b.scope scope)) (List.rev b.waiting);
  b.waiting <- [];
  cleared b;
  if List.exists (fun (p : piece) -> p.net = "" && not p.bare) b.added then begin
    (* A net goes along copper that is joined end to end on a layer: from a pad to the
       trace that starts on it, along the trace's stretches, through a via to the other
       layers. A place is a net's where copper of that net ends there, on that layer. *)
    let net_of = nets_of b and known = Hashtbl.create 1024 in
    let key (x, y) side = (Float.round (x *. 1e4), Float.round (y *. 1e4), side) in
    let ends (p : piece) =
      match p.shape with
      | Line (a, c, _) -> [ a; c ]
      | Arc ((cx, cy), big, _, from, sweep) -> [ (cx +. (big *. cos from), cy +. (big *. sin from)); (cx +. (big *. cos (from +. sweep)), cy +. (big *. sin (from +. sweep))) ]
      | _ -> []
    in
    let places (p : piece) = List.concat_map (fun e -> List.map (key e) p.on) (ends p) in
    List.iter
      (fun (p : part) ->
        List.iter
          (fun (d : Circuit_footprint.pad) ->
            let net = net_of (p.name ^ "." ^ d.number) in
            if net <> "" && d.plated then List.iter (fun side -> Hashtbl.replace known (key (fst (placed p d)) side) net) (if d.through then b.layers else [ (if p.back then Back else Front) ]))
          p.footprint.pads)
      b.parts;
    List.iter (fun (p : piece) -> if p.net <> "" && not p.bare then List.iter (fun k -> if not (Hashtbl.mem known k) then Hashtbl.replace known k p.net) (places p)) b.added;
    let all = Array.of_list b.added in
    let given = Array.make (Array.length all) "" in
    let unnamed = ref (List.filter (fun i -> all.(i).net = "" && not all.(i).bare) (List.init (Array.length all) Fun.id)) in
    (* along the copper, a stretch at a time, until nothing more is named *)
    let rec spread () =
      let still =
        List.filter
          (fun i ->
            let at = places all.(i) in
            match List.find_map (Hashtbl.find_opt known) at with
            | Some net -> given.(i) <- net; List.iter (fun k -> if not (Hashtbl.mem known k) then Hashtbl.replace known k net) at; false
            | None -> true)
          !unnamed
      in
      let more = List.length still < List.length !unnamed in
      unnamed := still;
      if more then spread ()
    in
    spread ();
    b.added <-
      Array.to_list
        (Array.mapi
           (fun i (p : piece) -> if given.(i) = "" then p else { p with net = given.(i); what = (if String.length p.what >= 2 && String.sub p.what 0 2 = "a " then given.(i) ^ String.sub p.what 1 (String.length p.what - 1) else p.what) })
           all)
  end

(* A board built: its outline, in the board's own plane, and what [build] makes on it.
   It goes with the model being built, where the frame this is called in is: its front
   at that frame's z = 0. *)
let built ?(clearance = 0.2) ?edge ?(layers = [ Front; Back ]) ?(thickness = 1.6) ?(mask = 0.05) ?coat name outline build =
  if !building <> None then failwith (Printf.sprintf "%s: a board is built inside another's" name);
  let b = { name; outline; layers; clearance; edge = Option.value ~default:clearance edge; parts = []; nets = []; copper = []; added = []; cut = []; frame = !G.ambient; scope = !G.scope; feature = !G.current; thickness; drilled = []; pours = []; keeps = []; clears = []; drawn = []; mask; coat; waiting = [] } in
  building := Some b;
  let net_was = !net_now and side_was = !side_now in
  net_now := "";
  side_now := Front;
  Fun.protect ~finally:(fun () -> building := None; net_now := net_was; side_now := side_was) (fun () -> build (); settled b);
  made := b :: List.filter (fun (o : t) -> o.name <> b.name) !made;
  b

(* The board as a solid, to be a part like another: a plate of its outline, the front
   of it at z = 0 and its thickness below, with its holes of a millimetre or more
   through it (a via's is left out: a board has thousands). In the frame the board was
   built in, which is the frame this is called in. *)
let plate b = S.extrude ~holes:(b.cut @ List.filter_map (fun (at, d) -> if d >= 1. then Some (S.circle "hole" at (0.5 *. d)) else None) (holes b)) ~lo:(-.b.thickness) ~hi:0. b.outline

(* A board built, as its solid: what a model of a board is. *)
let make ?clearance ?edge ?layers ?thickness ?mask ?coat name outline build = plate (built ?clearance ?edge ?layers ?thickness ?mask ?coat name outline build)
