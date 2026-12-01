(* A board written out for the page that draws it with the graphics card
   (web/board.html): every piece of copper as sixteen numbers, its box, its shape, its
   layer, its colour and its net, in the order they are to be drawn (the back first,
   what goes through the board over that, the holes, then where the mask is open on the
   board itself and the silkscreen); the outline as points; each pour as its cells'
   values. The page is one file with all of it inside.

   The number that says a piece's shape says what the piece is too, in its tens: copper
   under the mask (0), copper bare at a pad (10), the mask open (20), silkscreen (30). *)
open Circuit_copper

(* Whole numbers as text: 32 bits each, then base 64. *)
let words l =
  let b = Bytes.create (4 * Array.length l) in
  Array.iteri (fun i x -> Bytes.set_int32_le b (4 * i) (Int32.of_int x)) l;
  Png.base64 (Bytes.to_string b)

(* Numbers as text: 32 bits each, then base 64. *)
let floats l =
  let b = Bytes.create (4 * List.length l) in
  List.iteri (fun i x -> Bytes.set_int32_le b (4 * i) (Int32.bits_of_float x)) l;
  Png.base64 (Bytes.to_string b)

(* The parts' bodies, each a box of fifteen numbers in the board's own frame (its front
   at z = 0, z towards whoever looks at the front): the box's three edges from one
   corner, that corner, and its colour. A part on the back is seen from the front as in
   a mirror, and stands on the back face, downwards. *)
let bodies (b : Circuit_board.t) =
  List.concat_map
    (fun (p : Circuit_board.part) ->
      match p.footprint.body with
      | None -> []
      (* a part whose own shape is shown (Circuit_board.modelled) is no box *)
      | Some _ when Circuit_footprint.shown p.footprint -> []
      | Some ((x0, y0, z0), (x1, y1, z1)) ->
          let side = if p.back then -1. else 1. in
          let ex, ey = turned (side, 0.) p.turn and fx, fy = turned (0., 1.) p.turn in
          let cx, cy = turned (side *. x0, y0) p.turn ++ p.at in
          let r, g, bl = Option.value ~default:(0.13, 0.13, 0.14) p.colour in
          [ ex *. (x1 -. x0); ey *. (x1 -. x0); 0.; fx *. (y1 -. y0); fy *. (y1 -. y0); 0.; 0.; 0.; side *. (z1 -. z0); cx; cy; (if p.back then -.b.thickness -. z0 else z0); r; g; bl ])
    (List.rev b.parts)

(* The board as data: what the page that draws it alone is written with, and what the
   model's own page asks for to draw the copper on the board where it is in the model. *)
let layers_all (b : Circuit_board.t) = (1 lsl List.length b.layers) - 1

(* [grids]: each pour and each area of copper also as its values on a fine grid, for the
   page a board is drawn in alone (web/board.html), worked out here; the model's page works
   them out itself, a pixel at a time, and is not sent them. *)
let data ?(grids = true) (b : Circuit_board.t) =
  timed (b.name ^ ": its data for the page") @@ fun () ->
  let pads = Circuit_board.pads b in
  let pieces = pads @ b.copper @ List.rev b.added in
  let nets = List.sort_uniq compare (List.filter (( <> ) "") (List.map (fun p -> p.net) pieces)) in
  let index = Hashtbl.create 64 in
  List.iteri (fun i n -> Hashtbl.replace index n i) nets;
  let colour net = match Hashtbl.find_opt index net with Some i -> let r, g, bl = Circuit_draw.palette.(i mod Array.length Circuit_draw.palette) in [ float_of_int r /. 255.; float_of_int g /. 255.; float_of_int bl /. 255. ] | None -> [ 0.6; 0.6; 0.6 ] in
  let layer side = let rec at i = function [] -> -1 | s :: rest -> if s = side then i else at (i + 1) rest in at 0 b.layers in
  let numbers ?(what = 0.) (p : piece) ~layer ~colour ~net =
    let (lx, ly), (hx, hy) = (p.lo, p.hi) in
    [ lx; ly; hx; hy ]
    @ (match p.shape with
      | Line ((ax, ay), (bx, by), r) -> [ ax; ay; bx; by; r; 0.; what ]
      | Rounded ((cx, cy), hw, hh, r, turn) -> [ cx; cy; hw; hh; r; turn *. Float.pi /. 180.; what +. 1. ]
      | Arc ((cx, cy), big, r, from, sweep) -> [ cx; cy; big; r; from; sweep; what +. 2. ]
      | Any -> invalid_arg "an outline of its own is not drawn from numbers")
    @ [ layer ] @ colour @ [ net ]
  in
  (* a pad is bare of the mask; a trace and a via are under it *)
  let bare_at = Hashtbl.create 1024 in
  List.iter (fun (p : piece) -> if not p.bare then Hashtbl.replace bare_at (p.what, p.lo, p.hi) ()) pads;
  let drawn (p : piece) =
    numbers p ~what:(if Hashtbl.mem bare_at (p.what, p.lo, p.hi) then 10. else 0.) ~layer:(match p.on with [ s ] -> float_of_int (layer s) | _ -> -1.) ~colour:(colour p.net)
      ~net:(match Hashtbl.find_opt index p.net with Some i -> float_of_int i | None -> -1.)
  in
  (* what is over the faces: the mask open on the board itself, then the silkscreen *)
  let over sheet what colour = List.concat_map (fun side -> List.concat_map (fun (p : piece) -> if p.shape = Any then [] else numbers p ~what ~layer:(float_of_int (layer side)) ~colour ~net:(-3.)) (Circuit_board.drawings b sheet side)) [ Back; Front ] in
  (* copper of an outline of its own is drawn as a pour is: from its field's values at small cells *)
  let copper, own = List.partition (fun p -> p.shape <> Any) (List.filter (fun p -> not p.bare) pieces) in
  let on_one side = List.filter (fun p -> p.on = [ side ]) copper and through = List.filter (fun p -> List.length p.on > 1) copper in
  let holes = List.map (fun (at, d) -> piece "a hole" ~net:"" b.layers (disc at (0.5 *. d))) (Circuit_board.holes b) in
  let ordered = List.concat_map on_one (List.rev b.layers) @ through in
  let instances =
    List.concat_map drawn ordered @ List.concat_map (fun h -> numbers h ~layer:(-1.) ~colour:[ 0.07; 0.07; 0.07 ] ~net:(-2.)) holes @ over Mask 20. [ 0.62; 0.54; 0.32 ] @ over Silk 30. [ 0.95; 0.95; 0.91 ]
  in
  let loop sketch = List.concat_map (fun span -> match List.rev (Sketch.points span) with _ :: rest -> List.rev rest | [] -> []) (Array.to_list sketch) in
  let outline = List.concat_map (fun span -> match List.rev (Sketch.points span) with _ :: rest -> List.rev rest | [] -> []) (Array.to_list b.outline) in
  let xs = List.map fst outline and ys = List.map snd outline in
  let num x = Json.Num x in
  let own =
    if not grids then []
    else
    List.map
      (fun (p : piece) ->
        let (lx, ly), (hx, hy) = (p.lo, p.hi) in
        let cell = Float.max 0.02 (Float.max (hx -. lx) (hy -. ly) /. 256.) in
        let x0 = lx -. cell and y0 = ly -. cell in
        let nx = int_of_float (Float.ceil ((hx -. lx) /. cell)) + 2 and ny = int_of_float (Float.ceil ((hy -. ly) /. cell)) + 2 in
        let read = piece_reader p in
        let values = List.init (nx * ny) (fun k -> read (x0 +. ((float_of_int (k mod nx) +. 0.5) *. cell), y0 +. ((float_of_int (k / nx) +. 0.5) *. cell))) in
        Json.Obj
          [ ("net", num (match Hashtbl.find_opt index p.net with Some i -> float_of_int i | None -> -1.)); ("layer", num (float_of_int (match p.on with s :: _ -> layer s | [] -> 0))); ("x0", num x0); ("y0", num y0); ("cell", num cell);
            ("nx", num (float_of_int nx)); ("ny", num (float_of_int ny)); ("colour", Json.Arr (List.map num (colour p.net))); ("solid", num 1.); ("values", Json.Str (floats values)) ])
      own
  in
  let pours =
    List.map
      (fun (p : Circuit_pour.t) ->
        (* an island that was dropped is no pour: its cells are said to be outside *)
        let value k = let v = p.value.(k) in if not (Float.is_finite v) then 1e6 else if v < 0. && not p.kept.(p.island.(k)) then Float.abs v else v in
        (* a large pour is thinned to about a million cells for the page: every [by]th cell each way *)
        let by = max 1 (int_of_float (Float.ceil (sqrt (float_of_int (p.nx * p.ny) /. 1e6)))) in
        let nx = (p.nx + by - 1) / by and ny = (p.ny + by - 1) / by and half = by / 2 in
        let values = List.init (nx * ny) (fun k -> let i = min (p.nx - 1) (((k mod nx) * by) + half) and j = min (p.ny - 1) (((k / nx) * by) + half) in value ((j * p.nx) + i)) in
        let x0 = p.x0 +. (p.cell *. (float_of_int half +. 0.5)) -. (0.5 *. p.cell *. float_of_int by) and y0 = p.y0 +. (p.cell *. (float_of_int half +. 0.5)) -. (0.5 *. p.cell *. float_of_int by) in
        Json.Obj
          [ ("net", num (match Hashtbl.find_opt index p.net with Some i -> float_of_int i | None -> -1.)); ("layer", num (float_of_int (layer p.side))); ("x0", num x0); ("y0", num y0); ("cell", num (p.cell *. float_of_int by));
            ("nx", num (float_of_int nx)); ("ny", num (float_of_int ny)); ("colour", Json.Arr (List.map num (colour p.net))); ("values", Json.Str (floats values)) ])
      (if grids then Circuit_board.poured b else [])
  in
  (* ---- The fills, drawn by the page a place at a time ----
     The page works a fill out at every pixel it shows of it, as the kernel's rule has it
     (Circuit_pour): in the board, as far from its edge as the fill keeps; in its area if it
     has one, and out of the areas kept free on its layer; as far from copper of other nets
     as its clearance, and from holes; and outside the ring round each pad of its net it
     relieves, but for the spokes. Nothing of it is worked out here but where things are: a
     grid over the board whose every cell lists, for a layer, the areas that reach it and
     whether the cell's middle is inside each, then the edges of those areas near it, then
     the pieces of copper near it. A place is inside an area where the middle of its cell
     is and the line from there to it crosses the area's edge an even number of times
     (an area's edge is exact: Circuit_area). Islands are not told apart.

     Every layer has its lists. The page draws the front's seen from in front and the back's
     from behind, and a layer inside the board when it is asked to show that one. *)
  let pieces_drawn = Array.of_list (ordered @ holes) in
  let relieved_pins = Hashtbl.create 64 in
  List.iter (fun (f : Circuit_board.fill) -> match f.relief with Some r -> List.iter (fun ((pad : piece), _) -> Hashtbl.replace relieved_pins pad.what ()) (Circuit_board.relieved b f.net r) | None -> ()) b.pours;
  (* the areas: the board itself, then each fill's own, then those kept free, then each area of copper; each
     with what it is (0 the board, 1 a fill's own, 2 kept free, 3 copper), the layers it is of, its net (copper's;
     none: -1), its edge and its box *)
  let board_spans = List.concat_map Array.to_list (b.outline :: b.cut) in
  let regions = List.filter (fun (p : piece) -> p.region <> None) pieces in
  let bit side = 1 lsl layer side in
  let net_index net = match Hashtbl.find_opt index net with Some i -> i | None -> -1 in
  let pour_areas = List.filter_map (fun (f : Circuit_board.fill) -> Option.map (fun (a : Circuit_board.placed) -> (1, bit f.side, -1, a.spans, Some (a.lo, a.hi))) f.within) b.pours in
  let areas =
    (0, layers_all b, -1, board_spans, None)
    :: pour_areas
    @ List.map (fun (_, sides, (a : Circuit_board.placed)) -> (2, List.fold_left (fun m s -> m lor bit s) 0 sides, -1, a.spans, Some (a.lo, a.hi))) b.keeps
    (* copper of an area of its own, an electrode: an area too, drawn as a fill that is that area alone; and a
       fill of another net keeps as clear of it as of any copper *)
    @ List.map (fun (p : piece) -> (3, List.fold_left (fun m s -> m lor bit s) 0 p.on, net_index p.net, Array.to_list (Option.value ~default:[||] p.outline), Some (p.lo, p.hi))) regions
  in
  let first_region = 1 + List.length pour_areas + List.length b.keeps in
  let areas = Array.of_list areas in
  let fill_data =
    begin
      let (lx, ly), (hx, hy) = Circuit_board.box b in
      let cell = Float.max 0.5 (sqrt ((hx -. lx) *. (hy -. ly) /. 250000.)) in
      let nx = int_of_float (Float.ceil ((hx -. lx) /. cell)) and ny = int_of_float (Float.ceil ((hy -. ly) /. cell)) in
      (* every layer has the grid's cells after those of the one before *)
      let seen = List.init (List.length b.layers) Fun.id in
      let cells_of = nx * ny in
      let lists = Array.make (cells_of * List.length seen) [] in
      (* how far from a piece a fill may be told by it: its clearance, and round a pad it relieves, the ring's gap *)
      let reach = List.fold_left (fun m (f : Circuit_board.fill) -> Float.max m (Option.value ~default:b.clearance f.clearance)) 0. b.pours in
      let ring = List.fold_left (fun m (f : Circuit_board.fill) -> match f.relief with Some (g, _) -> Float.max m g | None -> m) reach b.pours in
      (* and how far from a piece the page looks for it besides: a via's tube seen from the side, a layer's
         shadow on the one under it *)
      let near = 0.5 in
      let reach = Float.max reach near and ring = Float.max ring near in
      let margin = List.fold_left (fun m (f : Circuit_board.fill) -> Float.max m f.margin) 0. b.pours in
      let across = 0.5 *. cell *. sqrt 2. in
      let middle c = (lx +. ((float_of_int (c mod nx) +. 0.5) *. cell), ly +. ((float_of_int (c / nx) +. 0.5) *. cell)) in
      let cells (x0, y0) (x1, y1) k =
        let i0 = max 0 (int_of_float (Float.floor ((x0 -. lx) /. cell))) and i1 = min (nx - 1) (int_of_float (Float.floor ((x1 -. lx) /. cell))) in
        let j0 = max 0 (int_of_float (Float.floor ((y0 -. ly) /. cell))) and j1 = min (ny - 1) (int_of_float (Float.floor ((y1 -. ly) /. cell))) in
        for j = j0 to j1 do for i = i0 to i1 do k ((j * nx) + i) done done
      in
      (* an edge of an area: eight numbers, a line's two ends or an arc's middle, radius, start and sweep *)
      let spans = ref [] and count = ref 0 in
      let numbered =
        Array.mapi
          (fun a (_, _, _, edge, _) ->
            List.map
              (fun (s : Sketch.span) ->
                let nums =
                  match s.arc with
                  | None -> [ 0.; float_of_int a; fst s.a; snd s.a; fst s.b; snd s.b; 0.; 0. ]
                  | Some ((cx, cy), ccw) -> [ 1.; float_of_int a; cx; cy; Sketch.radius s; Float.atan2 (snd s.a -. cy) (fst s.a -. cx); (if ccw then 1. else -1.) *. Sketch.sweep s; 0. ]
                in
                spans := List.rev_append nums !spans;
                incr count;
                (!count - 1, s))
              edge)
          areas
      in
      let insides = Array.map (fun (_, _, _, edge, _) -> lazy (Circuit_area.inside_of edge)) areas in
      List.iteri
        (fun slot l ->
          let base = slot * cells_of in
          let mine = Array.map (fun (kind, layers, _, _, _) -> kind = 0 || (layers lsr l) land 1 = 1) areas in
          (* each area of the layer that reaches a cell, and whether the cell's middle is in it *)
          Array.iteri
            (fun a (_, _, _, _, box) ->
              if mine.(a) then begin
                let inside = Lazy.force insides.(a) in
                let (x0, y0), (x1, y1) = match box with Some b -> b | None -> ((lx, ly), (hx, hy)) in
                cells (x0, y0) (x1, y1) (fun c -> lists.(base + c) <- (((if inside (middle c) then 3 else 2) lsl 30) lor a) :: lists.(base + c))
              end)
            areas;
          (* their edges, each in the cells it passes through or near: those whose middle is within the cell's reach of it *)
          Array.iteri
            (fun a edge ->
              if mine.(a) then
                List.iter
                  (fun (n, (s : Sketch.span)) ->
                    (* as far as a fill may be told by it: the board's edge by its margin, copper's by its clearance *)
                    let room = (match areas.(a) with 0, _, _, _, _ -> margin | 3, _, _, _, _ -> reach | _ -> 0.) +. 1e-3 in
                    let (x0, y0), (x1, y1) = Circuit_area.span_box s in
                    cells (x0 -. room, y0 -. room) (x1 +. room, y1 +. room) (fun c -> if Circuit_area.far (middle c) s <= across +. room then lists.(base + c) <- ((1 lsl 30) lor n) :: lists.(base + c)))
                  edge)
            numbered;
          (* the layer's pieces: the cells any place of which is as near one as a fill may be told by it *)
          let side = List.nth b.layers l in
          Array.iteri
            (fun i (p : piece) ->
              if List.mem side p.on then begin
                let reach = if Hashtbl.mem relieved_pins p.what && List.length p.on > 1 then ring else reach in
                let (x0, y0), (x1, y1) = (p.lo, p.hi) in
                match Circuit_copper.value p.shape with
                | None -> cells (x0 -. reach, y0 -. reach) (x1 +. reach, y1 +. reach) (fun c -> lists.(base + c) <- i :: lists.(base + c))
                | Some far -> cells (x0 -. reach, y0 -. reach) (x1 +. reach, y1 +. reach) (fun c -> if far (middle c) <= across +. reach then lists.(base + c) <- i :: lists.(base + c))
              end)
            pieces_drawn)
        seen;
      let total = Array.length lists in
      let starts = Array.make (total + 1) 0 in
      Array.iteri (fun c l -> starts.(c + 1) <- starts.(c) + List.length l) lists;
      let items = Array.make starts.(total) 0 in
      Array.iteri (fun c l -> List.iteri (fun k v -> items.(starts.(c) + k) <- v) (List.rev l)) lists;
      let within_index = ref 0 in
      let net_number net = match Hashtbl.find_opt index net with Some i -> float_of_int i | None -> -1. in
      (* where a layer's cells start among all, or -1 for a layer that is not seen *)
      let base l = match List.find_index (( = ) l) seen with Some slot -> float_of_int (slot * cells_of) | None -> -1. in
      let fills =
        List.map
          (fun (f : Circuit_board.fill) ->
            let within = match f.within with Some _ -> incr within_index; !within_index | None -> -1 in
            let gap, spoke = Option.value ~default:(0., 0.) f.relief in
            (* the box it is drawn in: its area's, or the board's *)
            let (x0, y0), (x1, y1) = match f.within with Some a -> (a.lo, a.hi) | None -> ((lx, ly), (hx, hy)) in
            Json.Arr (List.map num ([ net_number f.net; float_of_int (layer f.side); Option.value ~default:b.clearance f.clearance; f.margin; gap; spoke; float_of_int within; 0. ] @ colour f.net @ [ base (layer f.side); x0; y0; x1; y1 ])))
          b.pours
        @ List.mapi
            (fun k (p : piece) ->
              let l = layer (List.hd p.on) in
              Json.Arr (List.map num ([ net_number p.net; float_of_int l; 0.; 0.; 0.; 0.; float_of_int (first_region + k); 1. ] @ colour p.net @ [ base l; fst p.lo; snd p.lo; fst p.hi; snd p.hi ])))
            regions
      in
      [ ("fills", Json.Arr fills);
        ("grid", Json.Arr (List.map num [ lx; ly; cell; float_of_int nx; float_of_int ny ]));
        ("areas", Json.Arr (Array.to_list (Array.map (fun (kind, layers, net, _, _) -> Json.Arr [ num (float_of_int kind); num (float_of_int layers); num (float_of_int (net + 1)); num 0. ]) areas)));
        ("spans", Json.Str (floats (List.rev !spans)));
        ("starts", Json.Str (words starts)); ("items", Json.Str (words items));
        ("relieved", Json.Str (words (Array.map (fun (p : piece) -> if Hashtbl.mem relieved_pins p.what && List.length p.on > 1 then 1 else 0) pieces_drawn))) ]
    end
  in
  let axis k = Json.Arr (List.init 3 (fun i -> num b.frame.r.(i).(k))) in
  Json.Obj
    ([ ("name", Json.Str b.name); ("feature", num (float_of_int b.feature)); ("layers", Json.Arr (List.map (fun s -> Json.Str (said s)) b.layers)); ("nets", Json.Arr (List.map (fun n -> Json.Str n) nets));
        ("names", Json.Arr (List.map (fun (p : piece) -> Json.Str p.what) (ordered @ holes))); ("instances", Json.Str (floats instances));
        ("outline", Json.Arr (List.map (fun (x, y) -> Json.Arr [ num x; num y ]) outline));
        ("cuts", Json.Arr (List.map (fun cut -> Json.Arr (List.map (fun (x, y) -> Json.Arr [ num x; num y ]) (loop cut))) b.cut));
        ("box", Json.Arr (List.map num [ List.fold_left Float.min infinity xs; List.fold_left Float.min infinity ys; List.fold_left Float.max neg_infinity xs; List.fold_left Float.max neg_infinity ys ]));
        ("pours", Json.Arr (pours @ own));
      ("bodies", Json.Str (floats (bodies b)));
      (* where its plane is in its model: the frame's three axes and its origin, and how thick the board is *)
      ("x", axis 0); ("y", axis 1); ("z", axis 2); ("o", Json.Arr (List.map num (Array.to_list b.frame.t))); ("thickness", num b.thickness); ("drawn", num (float_of_int (Array.length pieces_drawn)));
      ("coat", match b.coat with Some (r, g, bl) -> Json.Arr [ num r; num g; num bl ] | None -> Json.Null) ]
    @ fill_data)

let write ~template (b : Circuit_board.t) =
  let data = data b in
  let mark = "/*BOARD*/null" in
  let page = In_channel.with_open_bin template In_channel.input_all in
  let rec find i = if i + String.length mark > String.length page then failwith (template ^ " has no place for a board in it") else if String.sub page i (String.length mark) = mark then i else find (i + 1) in
  let i = find 0 in
  String.sub page 0 i ^ Json.to_string data ^ String.sub page (i + String.length mark) (String.length page - i - String.length mark)
