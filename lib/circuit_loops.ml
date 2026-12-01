(* A layer's edge, found in the plane: what a field is below zero in, as closed loops of
   lines and arcs. It is what the kernel does to a solid to find its edges and corners,
   in two dimensions, where an edge is a curve and a corner a point.

   A field of copper is built of shapes whose own edges are lines and arcs, and so is
   that of any of them grown by a length (a clearance, a mask's opening): a line or an
   arc grown is a line or an arc, with arcs round its ends. So the edge of whatever the
   field is made of them, their union or a pour's formula, is made of stretches of
   those curves, and is found exactly:

   1. the curves that may be part of the edge are gathered: the outline of every shape
      the field is made of, grown where the field grows it. More than are needed does
      no harm;
   2. each is cut where another crosses it, or runs along it;
   3. the field decides. A stretch is on the edge where the field is below zero a hair
      to one side of it and not to the other, and it goes with what is inside on its
      left. Nothing else says what is copper: the curves only say where to ask;
   4. the stretches are joined end to end into loops. One that goes round counter-
      clockwise has copper inside it; a hole in the copper goes round clockwise.

   Lengths in millimetres. A place is found again to a tenth of a micrometre, and the
   field is asked a hundredth of a micrometre from a curve. *)
open Circuit_copper

type point = float * float

(* A curve from a place to a place: straight, or round a centre from an angle through a
   sweep, in radians, counter-clockwise or (below zero) clockwise. *)
type curve = Straight of point * point | Round of point * float * float * float

(* Two places are one within [near]. A curve that comes within [touch] of another
   without going further into it only touches it, at one place: a trace ends on the
   middle of one as wide as itself, and its round end lies along the other's side to
   the last digit, a little over or a little short as the arithmetic falls. A stretch
   shorter than [least] is no stretch, and stretches are joined where they end within
   [joint] of each other. The field is asked [hair] to either side of a stretch. *)
let near = 1e-7
let touch = 1e-6
let least = 1e-6
(* where one stretch ends and the next begins: more than twice a [hair], as two stretches
   that are one edge to within a hair may each be the one kept (and a design's places
   given to a ten thousandth of a millimetre may meet as far apart as that) *)
let joint = 3e-5
let hair = 1e-5

(* Where several curves meet all but at one place, the stretches of the edge can end and
   start a hair further apart than [joint]: a gap of no more than this is bridged by a
   straight line, a thousandth of the least a maker draws. *)
let mend = 1e-3

(* ---- A curve ---- *)

let at c t =
  match c with
  | Straight (a, b) -> along a b t
  | Round ((cx, cy), r, from, sweep) -> let a = from +. (t *. sweep) in (cx +. (r *. cos a), cy +. (r *. sin a))

let length = function Straight (a, b) -> far a b | Round (_, r, _, sweep) -> r *. Float.abs sweep

(* The way it goes at a place along it, a unit long. *)
let heading c t =
  match c with
  | Straight (a, b) -> let l = far a b in let dx, dy = sub b a in (dx /. l, dy /. l)
  | Round (_, _, from, sweep) -> let a = from +. (t *. sweep) in if sweep >= 0. then (-.sin a, cos a) else (sin a, -.cos a)

let part c t0 t1 = match c with Straight (a, b) -> Straight (along a b t0, along a b t1) | Round (o, r, from, sweep) -> Round (o, r, from +. (t0 *. sweep), (t1 -. t0) *. sweep)
let backwards = function Straight (a, b) -> Straight (b, a) | Round (o, r, from, sweep) -> Round (o, r, from +. sweep, -.sweep)

(* How far along an arc an angle is, from 0 to 1, or none where the arc is not. *)
let along_arc from sweep angle =
  let t = (if sweep >= 0. then angle -. from else from -. angle) in
  let t = t -. (turn *. Float.floor (t /. turn)) in
  let t = if turn -. t < 1e-9 then 0. else t in
  let t = t /. Float.abs sweep in
  if t <= 1. +. 1e-9 then Some (Float.min 1. t) else None

(* ---- Where two cross, as how far along each; and where they run along each other, their ends ---- *)

let on_line (a, b) p = let d = sub b a in dot (sub p a) d /. dot d d

let crossings c d =
  match (c, d) with
  | Straight (a, b), Straight (p, q) ->
      let r = sub b a and s = sub q p in
      let den = cross r s and size = sqrt (dot r r *. dot s s) in
      if Float.abs den > 1e-9 *. size then [ (cross (sub p a) s /. den, cross (sub p a) r /. den) ]
      else if Float.abs (cross (sub p a) r) /. sqrt (dot r r) < near then
        (* along one line: each is cut at the other's ends *)
        [ (on_line (a, b) p, 0.); (on_line (a, b) q, 1.); (0., on_line (p, q) a); (1., on_line (p, q) b) ]
      else []
  | Straight (a, b), Round (o, r, from, sweep) | Round (o, r, from, sweep), Straight (a, b) ->
      let dir = sub b a and f = sub a o in
      let l2 = dot dir dir in
      let half = dot f dir and rest = dot f f -. (r *. r) in
      let under = (half *. half) -. (l2 *. rest) in
      (* how far the line passes from the centre, against the radius: within a touch of it, the line touches the circle at one place *)
      let passes = sqrt (Float.max 0. (dot f f -. (half *. half /. l2))) in
      let roots = if Float.abs (passes -. r) <= touch then [ -.half /. l2 ] else if under < 0. then [] else let root = sqrt under in [ (-.half +. root) /. l2; (-.half -. root) /. l2 ] in
      List.filter_map
        (fun t ->
          let x, y = along a b t in
          match along_arc from sweep (Float.atan2 (y -. snd o) (x -. fst o)) with
          | Some u -> Some (match c with Straight _ -> (t, u) | Round _ -> (u, t))
          | None -> None)
        roots
  | Round (o, r, from, sweep), Round (o', r', from', sweep') ->
      let between = sub o' o in
      let l = sqrt (dot between between) in
      let angle_of centre (x, y) = Float.atan2 (y -. snd centre) (x -. fst centre) in
      if l < near && Float.abs (r -. r') < near then
        (* on one circle: each is cut at the other's ends *)
        List.filter_map (fun (u, p) -> Option.map (fun t -> (t, u)) (along_arc from sweep (angle_of o p))) [ (0., at d 0.); (1., at d 1.) ]
        @ List.filter_map (fun (t, p) -> Option.map (fun u -> (t, u)) (along_arc from' sweep' (angle_of o' p))) [ (0., at c 0.); (1., at c 1.) ]
      else if l < near || l > r +. r' +. touch || l < Float.abs (r -. r') -. touch then []
      else
        let a = Float.atan2 (snd between) (fst between) in
        (* two circles within a touch of touching, from outside or one inside the other, touch at one place *)
        let k =
          if Float.abs (l -. (r +. r')) <= touch then 0.
          else if Float.abs (l -. Float.abs (r -. r')) <= touch then (if r >= r' then 0. else Float.pi)
          else Float.acos (Float.max (-1.) (Float.min 1. (((r *. r) +. (l *. l) -. (r' *. r')) /. (2. *. r *. l))))
        in
        List.filter_map
          (fun angle ->
            let p = (fst o +. (r *. cos angle), snd o +. (r *. sin angle)) in
            match (along_arc from sweep angle, along_arc from' sweep' (angle_of o' p)) with Some t, Some u -> Some (t, u) | _ -> None)
          (if k < 1e-9 || Float.pi -. k < 1e-9 then [ a +. k ] else [ a +. k; a -. k ])

(* ---- A shape's outline, counter-clockwise, grown by a length ---- *)

let ring o r = if r > near then [ Round (o, r, 0., turn) ] else []

(* Round a line from a to b, r from it. *)
let capsule a b r =
  if far a b < near then ring a r
  else
    let dx, dy = sub b a in
    let l = far a b in
    let n = (-.dy /. l *. r, dx /. l *. r) in
    let way = Float.atan2 dy dx in
    [ Straight (sub a n, sub b n); Round (b, r, way -. (Float.pi /. 2.), Float.pi); Straight ((fst b +. fst n, snd b +. snd n), (fst a +. fst n, snd a +. snd n)); Round (a, r, way +. (Float.pi /. 2.), Float.pi) ]

(* A span of a sketch as a curve. *)
let of_span (s : Sketch.span) =
  match s.arc with
  | None -> Straight (s.a, s.b)
  | Some (o, ccw) ->
      let from = Float.atan2 (snd s.a -. snd o) (fst s.a -. fst o) and upto = Float.atan2 (snd s.b -. snd o) (fst s.b -. fst o) in
      let sweep = if not ccw then (let t = from -. upto in -.(if t <= 1e-12 then t +. turn else t)) else let t = upto -. from in if t <= 1e-12 then t +. turn else t in
      Round (o, far s.a o, from, sweep)

(* Every curve the edge of a sketch's outline moved by a length may be made of, out or
   in: each span that far to either side of itself, and a circle of that length round
   each corner. Most of them are no part of it: the field says which are. *)
let beside d (spans : Sketch.t) =
  List.filter
    (fun c -> length c > near)
    (List.concat_map
       (fun (s : Sketch.span) ->
         (match of_span s with
          | Straight (a, b) ->
              let dx, dy = sub b a and l = far a b in
              let n = (-.dy /. l *. d, dx /. l *. d) in
              [ Straight (a ++ n, b ++ n); Straight (sub a n, sub b n) ]
          | Round (o, r, from, sweep) -> Round (o, r +. d, from, sweep) :: (if r -. d > near then [ Round (o, r -. d, from, sweep) ] else []))
         @ ring s.a d)
       (Array.to_list spans))

let outline ?(grown = 0.) ?(holes = []) (shape : shape) (drawn : Sketch.t option) =
  (* the openings in it are more of its edge: the field says which side of each is copper *)
  let drawn = match drawn with Some spans when holes <> [] -> Some (Array.concat (spans :: holes)) | other -> other in
  let whole = List.filter (fun c -> length c > near) in
  match shape with
  | Line (a, b, r) -> whole (capsule a b (r +. grown))
  | Arc (o, big, r, from, sweep) ->
      let r = r +. grown in
      let ends = (at (Round (o, big, from, sweep)) 0., at (Round (o, big, from, sweep)) 1.) in
      if big -. r < near then failwith "an arc of copper that is tighter than it is wide has no outline here yet"
      else
        whole
          [ Round (o, big +. r, from, sweep); Round (snd ends, r, from +. sweep, Float.pi); Round (o, big -. r, from +. sweep, -.sweep); Round (fst ends, r, from +. Float.pi, Float.pi) ]
  | Rounded (o, hw, hh, r, by) ->
      let hw = hw +. grown and hh = hh +. grown and r = Float.max 0. (r +. grown) in
      let w = hw -. r and h = hh -. r and by' = by *. Float.pi /. 180. in
      let put p = turned p by ++ o in
      let corner (x, y) from = if r > near then [ Round (put (x, y), r, from +. by', Float.pi /. 2.) ] else [] in
      whole
        ([ Straight (put (-.w, -.hh), put (w, -.hh)) ] @ corner (w, -.h) (-.Float.pi /. 2.) @ [ Straight (put (hw, -.h), put (hw, h)) ] @ corner (w, h) 0.
        @ [ Straight (put (w, hh), put (-.w, hh)) ] @ corner (-.w, h) (Float.pi /. 2.) @ [ Straight (put (-.hw, h), put (-.hw, -.h)) ] @ corner (-.w, -.h) Float.pi)
  | Any -> (
      match drawn with
      | None -> []
      | Some spans when Float.abs grown > near -> beside grown spans
      | Some spans ->
          whole (List.map of_span (Array.to_list spans)))

(* ---- How far inside a shape a place is, from its numbers: below zero inside ---- *)

let value = Circuit_copper.value

(* ---- The loops ---- *)

type found = {
  loops : curve list list;  (** each closed, what is inside on its left *)
  mended : int;  (** gaps of no more than [mend] bridged by a straight line *)
  loose : int;  (** runs of stretches that joined into no loop: none, when all is well *)
  loose_at : (point * point) list;  (** where each such run began and where it broke off *)
  asked : int;  (** stretches the field was asked about *)
}

(* A grid of the plane, to find what is near a place: squares of [cell]. *)
let square cell (x, y) = (int_of_float (Float.floor (x /. cell)), int_of_float (Float.floor (y /. cell)))

(* [curves]: all that may be part of the edge. [inside]: whether a place is inside,
   which is the field's word. *)
let trace ~inside curves =
  let curves = Array.of_list curves in
  let n = Array.length curves in
  (* which curves pass near which squares: gone along in steps *)
  let cell = 0.5 in
  let squares = Hashtbl.create (4 * n) in
  Array.iteri
    (fun i c ->
      let steps = max 1 (int_of_float (Float.ceil (length c /. (0.4 *. cell)))) in
      let seen = Hashtbl.create 8 in
      for k = 0 to steps do
        let a, b = square cell (at c (float_of_int k /. float_of_int steps)) in
        for da = -1 to 1 do
          for db = -1 to 1 do
            if not (Hashtbl.mem seen (a + da, b + db)) then (Hashtbl.replace seen (a + da, b + db) (); Hashtbl.replace squares (a + da, b + db) (i :: Option.value ~default:[] (Hashtbl.find_opt squares (a + da, b + db))))
          done
        done
      done)
    curves;
  (* where each is cut *)
  let cuts = Array.make n [] in
  let paired = Hashtbl.create (8 * n) in
  Hashtbl.iter
    (fun _ here ->
      let here = Array.of_list here in
      Array.iteri
        (fun k i ->
          for l = k + 1 to Array.length here - 1 do
            let j = here.(l) in
            let i, j = (min i j, max i j) in
            if not (Hashtbl.mem paired (i, j)) then begin
              Hashtbl.replace paired (i, j) ();
              List.iter
                (fun (t, u) ->
                  if t > -1e-9 && t < 1. +. 1e-9 && u > -1e-9 && u < 1. +. 1e-9 then (cuts.(i) <- t :: cuts.(i); cuts.(j) <- u :: cuts.(j)))
                (crossings curves.(i) curves.(j))
            end
          done)
        here)
    squares;
  (* the stretches between cuts, each once: two shapes may share an edge *)
  let stretches = ref [] and once = Hashtbl.create (8 * n) in
  let fine = 1e-4 in
  (* whether a stretch like this one is had already: its middle and its two ends where another's are, either way round *)
  let had s =
    let m = at s 0.5 and a = at s 0. and b = at s 1. in
    let i, j = square fine m in
    (* within a hair: two curves that run that close are one edge, as the field's word on
       either side of them, a hair away, cannot tell them apart *)
    let same o = far (at o 0.5) m < hair && ((far (at o 0.) a < hair && far (at o 1.) b < hair) || (far (at o 0.) b < hair && far (at o 1.) a < hair)) in
    let found = List.exists (fun di -> List.exists (fun dj -> List.exists same (Option.value ~default:[] (Hashtbl.find_opt once (i + di, j + dj)))) [ -1; 0; 1 ]) [ -1; 0; 1 ] in
    if not found then Hashtbl.replace once (i, j) (s :: Option.value ~default:[] (Hashtbl.find_opt once (i, j)));
    found
  in
  Array.iteri
    (fun i c ->
      let len = length c in
      let ts = List.sort compare (0. :: 1. :: List.filter (fun t -> t *. len > least && (1. -. t) *. len > least) cuts.(i)) in
      let rec go = function
        | t0 :: (t1 :: _ as rest) ->
            (* cuts nearer each other than a stretch is long are one cut *)
            if (t1 -. t0) *. len <= least && t1 < 1. then go (t0 :: List.tl rest)
            else begin
              (if (t1 -. t0) *. len > least then let s = part c t0 t1 in if not (had s) then stretches := s :: !stretches);
              go rest
            end
        | _ -> ()
      in
      go ts)
    curves;
  (* the field's word on each *)
  let kept =
    List.filter_map
      (fun s ->
        let x, y = at s 0.5 and hx, hy = heading s 0.5 in
        (* a short stretch is looked at closer: another curve may pass within a hair of it *)
        let hair = Float.min hair (0.05 *. length s) in
        let left = inside (x -. (hair *. hy), y +. (hair *. hx)) and right = inside (x +. (hair *. hy), y -. (hair *. hx)) in
        if left && not right then Some s else if right && not left then Some (backwards s) else None)
      !stretches
  in
  let asked = List.length !stretches in
  (* joined end to end: from where one ends, the one that starts there; of several, the one that turns least to the right *)
  let kept = Array.of_list kept in
  let starts = Hashtbl.create (2 * Array.length kept) in
  let fine = 1e-4 in
  Array.iteri (fun i s -> let k = square fine (at s 0.) in Hashtbl.replace starts k (i :: Option.value ~default:[] (Hashtbl.find_opt starts k))) kept;
  let used = Array.make (Array.length kept) false in
  let from_ p =
    let a, b = square fine p in
    List.concat (List.concat_map (fun da -> List.map (fun db -> List.filter (fun i -> (not used.(i)) && far (at kept.(i) 0.) p < joint) (Option.value ~default:[] (Hashtbl.find_opt starts (a + da, b + db)))) [ -1; 0; 1 ]) [ -1; 0; 1 ])
  in
  (* the nearest start within [mend], where none is within [joint] *)
  let mending p =
    let a, b = square fine p and k = int_of_float (Float.ceil (mend /. fine)) in
    let best = ref None in
    for da = -k to k do
      for db = -k to k do
        List.iter (fun i -> if not used.(i) then let d = far (at kept.(i) 0.) p in if d < mend && (match !best with Some (_, e) -> d < e | None -> true) then best := Some (i, d)) (Option.value ~default:[] (Hashtbl.find_opt starts (a + da, b + db)))
      done
    done;
    !best
  in
  let loops = ref [] and loose = ref 0 and loose_at = ref [] and mended = ref 0 and sliver = ref false in
  Array.iteri
    (fun first _ ->
      if not used.(first) then begin
        used.(first) <- true;
        let began = at kept.(first) 0. in
        (* of the stretches that start where [c] ends, the one that turns least to the right *)
        let best c next =
          let hx, hy = heading c 1. in
          let turning i = let x, y = heading kept.(i) 0. in Float.atan2 ((hx *. y) -. (hy *. x)) ((hx *. x) +. (hy *. y)) in
          List.fold_left (fun best i -> if turning i > turning best then i else best) (List.hd next) next
        in
        let rec follow last gone =
          let ended = at last 1. in
          (* round to where it began: one stretch alone is a loop only as a whole circle *)
          let whole = match gone with [ Round (_, _, _, sweep) ] -> Float.abs sweep > turn -. 1e-9 | [ _ ] -> false | _ -> true in
          if whole && far ended began < joint then Some (List.rev gone)
          else
            match from_ ended with
            | [] -> (
                match (mending ended, gone) with
                | Some (i, d), _ when (not whole) || far ended began >= d ->
                    used.(i) <- true;
                    incr mended;
                    follow kept.(i) (kept.(i) :: (if d > near then [ Straight (ended, at kept.(i) 0.) ] else []) @ gone)
                | _ when whole && far ended began < mend -> incr mended; Some (List.rev (Straight (ended, began) :: gone))
                (* a sliver where several curves cross all but at one place, which leads nowhere:
                   back to the corner before it, and the next way from there *)
                | _, _ :: (before :: _ as rest) when length last < mend && from_ (at before 1.) <> [] ->
                    let i = best before (from_ (at before 1.)) in
                    used.(i) <- true;
                    incr mended;
                    follow kept.(i) (kept.(i) :: rest)
                | _ ->
                    let rec all_of = function [] -> 0. | c :: rest -> length c +. all_of rest in
                    (* a run that is all sliver, shorter in all than a gap that is bridged, is no edge: left out *)
                    if all_of gone < mend then sliver := true else loose_at := (began, ended) :: !loose_at;
                    None)
            | next ->
                let i = best last next in
                used.(i) <- true;
                follow kept.(i) (kept.(i) :: gone)
        in
        sliver := false;
        match follow kept.(first) [ kept.(first) ] with
        | Some loop -> loops := loop :: !loops
        | None -> if !sliver then incr mended else incr loose
      end)
    kept;
  (* what was cut for the asking is one curve again where it runs on *)
  let run_on a b =
    match (a, b) with
    | Straight (p, q), Straight (q', r) when far q q' < joint && Float.abs (cross (sub q p) (sub r q)) < 1e-9 *. far p q *. far q r && dot (sub q p) (sub r q) > 0. -> Some (Straight (p, r))
    | Round (o, r, from, sweep), Round (o', r', _, sweep') when far o o' < near && Float.abs (r -. r') < near && sweep *. sweep' > 0. && Float.abs (sweep +. sweep') < turn -. 1e-9 -> Some (Round (o, r, from, sweep +. sweep'))
    | _ -> None
  in
  let joined loop =
    let rec go = function a :: b :: rest -> ( match run_on a b with Some c -> go (c :: rest) | None -> a :: go (b :: rest)) | short -> short in
    match go loop with
    | first :: (_ :: _ as rest) -> ( match run_on (List.nth rest (List.length rest - 1)) first with Some c -> c :: List.filteri (fun i _ -> i < List.length rest - 1) rest | None -> first :: rest)
    | short -> short
  in
  { loops = List.rev_map joined !loops; mended = !mended; loose = !loose; loose_at = List.rev !loose_at; asked }

(* ---- What a loop goes round ---- *)

(* The area inside a loop: above zero for one that goes round counter-clockwise. *)
let area loop =
  List.fold_left
    (fun sum c ->
      let a = at c 0. and b = at c 1. in
      sum +. (0.5 *. cross a b) +. match c with Straight _ -> 0. | Round (_, r, _, sweep) -> 0.5 *. r *. r *. (sweep -. sin sweep))
    0. loop

(* Whether a place is inside the loops: a line from it to the right crosses their curves
   an odd number of times. With the curves sorted by the heights they pass, so that a
   place is held against few of them. *)
(* How many times a line from a place to the right crosses a curve. *)
let crossed (px, py) c =
  match c with
  | Straight ((x0, y0), (x1, y1)) -> if (y0 > py) <> (y1 > py) && px < x0 +. ((py -. y0) *. (x1 -. x0) /. (y1 -. y0)) then 1 else 0
  | Round ((cx, cy), r, from, sweep) ->
      (* in the stretches of it that only rise or only fall, each held as a line is: by
         whether its two ends are to either side of the height, so that a corner
         the line goes through is counted once and not twice *)
      let lo = Float.min from (from +. sweep) and hi = Float.max from (from +. sweep) in
      let first = Float.ceil ((lo -. (Float.pi /. 2.)) /. Float.pi) in
      let rec tops k acc = let a = (Float.pi /. 2.) +. (k *. Float.pi) in if a < hi then tops (k +. 1.) (if a > lo then a :: acc else acc) else List.rev acc in
      let marks = (lo :: tops first []) @ [ hi ] in
      let rec count n = function
        | a0 :: (a1 :: _ as rest) ->
            let y0 = cy +. (r *. sin a0) and y1 = cy +. (r *. sin a1) in
            let n =
              if (y0 > py) <> (y1 > py) then
                let dy = py -. cy in
                let dx = sqrt (Float.max 0. ((r *. r) -. (dy *. dy))) in
                let x = if cos (0.5 *. (a0 +. a1)) >= 0. then cx +. dx else cx -. dx in
                if x > px then n + 1 else n
              else n
            in
            count n rest
        | _ -> n
      in
      count 0 marks

let rows_of cell loops =
  let rows = Hashtbl.create 4096 in
  List.iteri
    (fun id ->
      List.iter (fun c ->
          let ys = match c with Straight ((_, y0), (_, y1)) -> (Float.min y0 y1, Float.max y0 y1) | Round ((_, cy), r, _, _) -> (cy -. r, cy +. r) in
          for j = int_of_float (Float.floor (fst ys /. cell)) to int_of_float (Float.floor (snd ys /. cell)) do
            Hashtbl.replace rows j ((id, c) :: Option.value ~default:[] (Hashtbl.find_opt rows j))
          done))
    loops;
  fun (_, py) -> Option.value ~default:[] (Hashtbl.find_opt rows (int_of_float (Float.floor (py /. cell))))

let within loops =
  let row = rows_of 0.25 loops in
  fun p -> List.fold_left (fun n (_, c) -> n + crossed p c) 0 (row p) land 1 = 1

(* How deep each loop lies: how many of the others go round it. A loop round copper
   that is in no other is at 0; a hole in it at 1; copper standing in that hole, a pad
   in the clearing a pour leaves it, at 2. What is at an even depth goes round copper. *)
let depths loops =
  let row = rows_of 0.25 loops in
  List.mapi
    (fun id loop ->
      match loop with
      | [] -> 0
      | c :: _ ->
          (* a place a hair to the left of it: in the copper it bounds *)
          let x, y = at c 0.5 and hx, hy = heading c 0.5 in
          let p = (x -. (1e-4 *. hy), y +. (1e-4 *. hx)) in
          let counts = Hashtbl.create 8 in
          List.iter (fun (other, c) -> if other <> id then let n = crossed p c in if n > 0 then Hashtbl.replace counts other (n + Option.value ~default:0 (Hashtbl.find_opt counts other))) (row p);
          Hashtbl.fold (fun _ n deep -> if n land 1 = 1 then deep + 1 else deep) counts 0)
    loops

(* The loops held against the field they were found from, at places thrown at random:
   half anywhere over them, half within a third of a millimetre of their curves. How
   many were asked, and how many the loops and the field say differently of. A place
   so near the edge that the field changes within a tenth of a micrometre of it is not
   counted: neither says which side it is on. *)
let held_against ~inside ?says ?(places = 200_000) loops =
  let curves = Array.of_list (List.concat loops) in
  if Array.length curves = 0 then (0, 0)
  else begin
    let pts = List.concat_map (fun c -> [ at c 0.; at c 0.5; at c 1. ]) (Array.to_list curves) in
    let lx = List.fold_left (fun m p -> Float.min m (fst p)) infinity pts and hx = List.fold_left (fun m p -> Float.max m (fst p)) neg_infinity pts in
    let ly = List.fold_left (fun m p -> Float.min m (snd p)) infinity pts and hy = List.fold_left (fun m p -> Float.max m (snd p)) neg_infinity pts in
    (* what is held against the field: the loops themselves, or what something made of them says, a file read back *)
    let inside_loops = match says with Some f -> f | None -> within loops in
    let state = Random.State.make [| 52 |] in
    let asked = ref 0 and unlike = ref 0 in
    for k = 1 to places do
      let x, y =
        if k mod 2 = 0 then (lx -. 1. +. Random.State.float state (hx -. lx +. 2.), ly -. 1. +. Random.State.float state (hy -. ly +. 2.))
        else let px, py = at curves.(Random.State.int state (Array.length curves)) (Random.State.float state 1.) in (px -. 0.3 +. Random.State.float state 0.6, py -. 0.3 +. Random.State.float state 0.6)
      in
      let here = inside (x, y) in
      if List.for_all (fun (dx, dy) -> inside (x +. dx, y +. dy) = here) [ (1e-4, 0.); (-1e-4, 0.); (0., 1e-4); (0., -1e-4) ] then begin
        incr asked;
        (* The loops are asked by a line to the right, which may pass through the very
           place two curves meet, far away, where a file's whole digits leave a gap of
           a millionth: then they are asked again a little higher and a little lower.
           What truly differs has some size, and differs there too. *)
        if inside_loops (x, y) <> here && inside_loops (x, y +. 7e-6) <> here && inside_loops (x, y -. 13e-6) <> here then incr unlike
      end
    done;
    (!asked, !unlike)
  end

(* ---- A layer of a board ---- *)

(* Pieces by the squares their boxes reach, a little wider, to find those near a place. *)
let gathered ?(wider = 0.) (pieces : piece array) =
  let cell = 1. in
  let by = Hashtbl.create (4 * Array.length pieces + 16) in
  Array.iteri
    (fun i (p : piece) ->
      let a0, b0 = square cell (fst p.lo -. wider, snd p.lo -. wider) and a1, b1 = square cell (fst p.hi +. wider, snd p.hi +. wider) in
      for a = a0 to a1 do for c = b0 to b1 do Hashtbl.replace by (a, c) (i :: Option.value ~default:[] (Hashtbl.find_opt by (a, c))) done done)
    pieces;
  fun p -> Option.value ~default:[] (Hashtbl.find_opt by (square cell p))

let values (pieces : piece array) = Array.map (fun (p : piece) -> match value p.shape with Some v -> v | None -> piece_reader p) pieces

(* Some pieces together, each grown by a length, as one field with its edge: the pads of
   a side grown by what the solder mask is opened round them, or as they are for the
   paste. *)
let union ?(grown = 0.) ?(also = []) (pieces : piece list) =
  (* [also]: more pieces, taken as they are, not grown *)
  let grown_ones = List.length pieces in
  let pieces = Array.of_list (pieces @ also) in
  let by i = if i < grown_ones then grown else 0. in
  let value = values pieces and near_piece = gathered ~wider:(Float.max 0. grown) pieces in
  let inside p = List.exists (fun i -> value.(i) p < by i) (near_piece p) in
  (inside, trace ~inside (List.concat (List.mapi (fun i (p : piece) -> outline ~grown:(by i) ~holes:p.holes p.shape (outline_of p)) (Array.to_list pieces))))

(* A pour's edge. The pour is a formula: inside the board, as far from its edge and its
   openings as the pour keeps; further than the board's clearance from every piece of
   another net on its side; and in no hole. The curves its edge may be made of are the
   board's own moved in, each such piece's outline grown by the clearance, and the
   holes. What of it reaches no copper of its own net is an island on no net, and is
   left out: [islands] is how many are kept, and how many there were. *)
type poured = { net : string; side : side; edge : curve list list; islands : int * int; loose : int; loose_at : (point * point) list }

let pour (b : Circuit_board.t) (f : Circuit_board.fill) =
  let net = f.net and side = f.side and keeps = f.margin and clearance = Option.value ~default:b.clearance f.clearance in
  let all = List.filter (fun (p : piece) -> List.mem side p.on) (Circuit_board.pieces b) in
  let others = Array.of_list (List.filter (fun (p : piece) -> p.net <> net) all) and own = List.filter (fun (p : piece) -> p.net = net && not p.bare) all in
  let holes = Array.of_list (Circuit_board.holes b) in
  let value = values others and near_piece = gathered ~wider:clearance others in
  let near_hole = gathered (Array.map (fun (o, d) -> piece ~bare:true "hole" ~net:"" [ side ] (disc o (0.5 *. d))) holes) in
  let board = Circuit_board.inside b in
  let read (a : Circuit_board.placed) = let r = reader a.field in fun ((x, y) as p) -> if x < fst a.lo || y < snd a.lo || x > fst a.hi || y > snd a.hi then 1. else r p in
  let kept_to = Option.map read f.within in
  let keep_out = List.filter_map (fun (_, sides, a) -> if List.mem side sides then Some (read a) else None) b.keeps in
  (* the relief round each pad of its net: its ring cleared, but for its spokes *)
  let relieved = match f.relief with Some (gap, spoke) -> List.map (fun (pad, spokes) -> (pad, spokes, gap)) (Circuit_board.relieved b net (gap, spoke)) | None -> [] in
  let pads = Array.of_list (List.map (fun (pad, _, _) -> pad) relieved) in
  let pad_value = values pads and spoke_values = Array.of_list (List.map (fun (_, spokes, _) -> values (Array.of_list spokes)) relieved) in
  let gap_of = Array.of_list (List.map (fun (_, _, g) -> g) relieved) in
  let near_pad = gathered ~wider:(Array.fold_left Float.max 0. gap_of) pads in
  let in_ring p = List.exists (fun i -> pad_value.(i) p < gap_of.(i) && not (Array.exists (fun s -> s p < 0.) spoke_values.(i))) (near_pad p) in
  let inside p =
    board p > keeps
    && (match kept_to with Some w -> w p < 0. | None -> true)
    && (not (List.exists (fun i -> value.(i) p < clearance) (near_piece p)))
    && (not (List.exists (fun i -> let o, d = holes.(i) in far p o < 0.5 *. d) (near_hole p)))
    && (not (List.exists (fun k -> k p < 0.) keep_out))
    && not (in_ring p)
  in
  let area_curves (a : Circuit_board.placed) = List.map of_span a.spans in
  let curves =
    List.concat_map (beside keeps) (b.outline :: b.cut)
    @ List.concat_map (fun (p : piece) -> outline ~grown:clearance ~holes:p.holes p.shape (outline_of p)) (Array.to_list others)
    @ List.concat_map (fun (o, d) -> ring o (0.5 *. d)) (Array.to_list holes)
    @ (match f.within with Some a -> area_curves a | None -> [])
    @ List.concat_map (fun (_, sides, a) -> if List.mem side sides then area_curves a else []) b.keeps
    @ List.concat_map (fun ((pad : piece), spokes, gap) -> outline ~grown:gap pad.shape (outline_of pad) @ List.concat_map (fun (s : piece) -> outline s.shape (outline_of s)) spokes) relieved
  in
  let found = trace ~inside curves in
  (* the islands: each loop that goes round copper, the smallest first, so that a place is in the innermost that holds it *)
  let round, about = List.partition (fun l -> area l > 0.) found.loops in
  let round = Array.of_list (List.sort (fun a c -> compare (area a) (area c)) round) in
  let holds = Array.map (fun l -> within [ l ]) round in
  let island p = let rec first i = if i >= Array.length round then None else if holds.(i) p then Some i else first (i + 1) in first 0 in
  (* a hair to the left of a curve that goes round what it bounds, which is inside it *)
  let inwards c = let x, y = at c 0.5 and hx, hy = heading c 0.5 in (x -. (1e-3 *. hy), y +. (1e-3 *. hx)) in
  let kept = Array.make (Array.length round) f.islands in
  List.iter (fun (p : piece) -> List.iter (fun c -> let q = inwards c in if inside q then match island q with Some i -> kept.(i) <- true | None -> ()) (outline p.shape (outline_of p))) own;
  let edge =
    List.filteri (fun i _ -> kept.(i)) (Array.to_list round)
    @ List.filter (fun hole -> match hole with c :: _ -> ( match island (inwards c) with Some i -> kept.(i) | None -> false) | [] -> false) about
  in
  { net; side; edge; islands = (Array.fold_left (fun n k -> if k then n + 1 else n) 0 kept, Array.length round); loose = found.loose; loose_at = found.loose_at }

(* The copper of a side as one field, pads, traces, vias and pours together: a place
   is in it where it is inside any piece of that side, or in a pour of it. Its edge,
   with how many pieces and curves it was found from, the field itself, and the pours. *)
let copper (b : Circuit_board.t) side =
  let pieces = Array.of_list (List.filter (fun (p : piece) -> (not p.bare) && List.mem side p.on) (Circuit_board.pieces b)) in
  let value = values pieces and near_piece = gathered pieces in
  let pours = List.filter_map (fun (f : Circuit_board.fill) -> if f.side = side then Some (pour b f) else None) b.pours in
  let poured = List.map (fun (p : poured) -> within p.edge) pours in
  let inside p = List.exists (fun i -> value.(i) p < 0.) (near_piece p) || List.exists (fun w -> w p) poured in
  let curves = List.concat_map (fun (p : piece) -> outline ~holes:p.holes p.shape (outline_of p)) (Array.to_list pieces) @ List.concat_map (fun (p : poured) -> List.concat p.edge) pours in
  (Array.length pieces, List.length curves, inside, trace ~inside curves, pours)

(* A loop as a sketch's outline, for whatever takes one: a whole circle as two halves. *)
let sketch loop =
  let spans =
    List.concat_map
      (fun c ->
        match c with
        | Straight (a, b) -> [ (a, b, None) ]
        | Round (o, _, _, sweep) when Float.abs sweep > turn -. 1e-9 -> [ (at c 0., at c 0.5, Some (o, sweep > 0.)); (at c 0.5, at c 1., Some (o, sweep > 0.)) ]
        | Round (o, _, _, sweep) -> [ (at c 0., at c 1., Some (o, sweep > 0.)) ])
      loop
  in
  Array.of_list (List.map (fun (a, b, arc) -> ({ name = "edge"; a; b; arc } : Sketch.span)) spans)

(* The loops as a drawing a browser shows: filled, a hole left open. *)
let svg ?(colour = "#b87333") loops =
  let pts = List.concat_map (fun loop -> List.concat_map (fun c -> [ at c 0.; at c 0.5; at c 1. ]) loop) loops in
  let lx = List.fold_left (fun m p -> Float.min m (fst p)) infinity pts and hx = List.fold_left (fun m p -> Float.max m (fst p)) neg_infinity pts in
  let ly = List.fold_left (fun m p -> Float.min m (snd p)) infinity pts and hy = List.fold_left (fun m p -> Float.max m (snd p)) neg_infinity pts in
  let b = Buffer.create 65536 in
  (* y runs down a drawing, so the picture is turned over *)
  Buffer.add_string b (Printf.sprintf "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"%.4f %.4f %.4f %.4f\">\n<path fill=\"%s\" fill-rule=\"nonzero\" d=\"" (lx -. 1.) (-.hy -. 1.) (hx -. lx +. 2.) (hy -. ly +. 2.) colour);
  List.iter
    (fun loop ->
      (match loop with c :: _ -> let x, y = at c 0. in Buffer.add_string b (Printf.sprintf "M%.5f %.5f" x (-.y)) | [] -> ());
      List.iter
        (fun c ->
          match c with
          | Straight (_, (x, y)) -> Buffer.add_string b (Printf.sprintf "L%.5f %.5f" x (-.y))
          | Round (_, r, _, sweep) ->
              (* in halves, so that a whole circle is drawn *)
              List.iter
                (fun t -> let x, y = at c t in Buffer.add_string b (Printf.sprintf "A%.5f %.5f 0 %d %d %.5f %.5f" r r (if Float.abs sweep /. 2. > Float.pi then 1 else 0) (if sweep > 0. then 0 else 1) x (-.y)))
                [ 0.5; 1. ])
        loop;
      Buffer.add_string b "Z\n")
    loops;
  Buffer.add_string b "\"/>\n</svg>\n";
  Buffer.contents b
