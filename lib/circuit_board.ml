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
  mutable thickness : float;
  mutable drilled : ((float * float) * float) list;  (** vias' holes: where, and how wide *)
  mutable pours : (string * side * float) list;  (** a net poured over a side, and how far it keeps from the edge *)
  mutable waiting : (int * Frame.t * (Frame.t -> unit)) list;
      (** what was made inside [each]: the scope it was made in, the frame it was made in there, and how it is made
          once that frame is known in the board's plane *)
}

(* The outline of a plain board, w by h, a corner at the origin. *)
let rect w h = S.polygon ~name:(fun i -> List.nth [ "bottom edge"; "right edge"; "top edge"; "left edge" ] i) [ (0., 0.); (w, 0.); (w, h); (0., h) ]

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
   no rectangle. What it is called is for the reports. It is drawn in the board's own
   plane, whatever frame this is in. *)
let copper ?net ?side what outline =
  let b = board () and net = Option.value ~default:!net_now net and side = Option.value ~default:!side_now side in
  add b [ piece what ~net [ side ] (Circuit_copper.drawn outline) ]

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

(* A net poured over all of a side that is left (Pour). *)
let pour ?net ?(side = Back) ?(edge = 0.3) () = let b = board () in b.pours <- b.pours @ [ (Option.value ~default:!net_now net, side, edge) ]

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
          piece pin ~net:(net_of pin) (if d.through then b.layers else [ (if p.back then Back else Front) ]) shape)
        p.footprint.pads)
    (List.rev b.parts)

(* All its copper. *)
let pieces b = pads b @ b.copper @ List.rev b.added

(* Every hole: the vias', and those of the pads that go through. *)
let holes b =
  b.drilled
  @ List.concat_map (fun (p : part) -> List.filter_map (fun (d : Circuit_footprint.pad) -> if d.through && d.drill > 0. then Some (fst (placed p d), d.drill) else None) p.footprint.pads) b.parts

(* Its pours, each worked out against the rest of its copper. *)
let poured b = List.map (fun (net, side, edge) -> Circuit_pour.fill ~outline:b.outline ~cuts:b.cut ~pieces:(pieces b) ~holes:(holes b) ~net ~side ~clearance:b.clearance ~edge ()) b.pours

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
            if net <> "" then List.iter (fun side -> Hashtbl.replace known (key (fst (placed p d)) side) net) (if d.through then b.layers else [ (if p.back then Back else Front) ]))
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
let built ?(clearance = 0.2) ?edge ?(layers = [ Front; Back ]) ?(thickness = 1.6) name outline build =
  if !building <> None then failwith (Printf.sprintf "%s: a board is built inside another's" name);
  let b = { name; outline; layers; clearance; edge = Option.value ~default:clearance edge; parts = []; nets = []; copper = []; added = []; cut = []; frame = !G.ambient; scope = !G.scope; thickness; drilled = []; pours = []; waiting = [] } in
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
let make ?clearance ?edge ?layers ?thickness name outline build = plate (built ?clearance ?edge ?layers ?thickness name outline build)
