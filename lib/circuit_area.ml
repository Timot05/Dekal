(* Areas of a board's plane: shapes made from others by joining, cutting, keeping what
   two share and growing, as a touch electrode is: its window, cut by lines into sectors,
   less a band, and a quarter of a millimetre inside that.

   An area is three things that say the same: its edge, as lines and arcs, each with the
   inside on its left; how far inside a place is ([value], below zero inside), worked out
   from those curves; and a field of the kernel's, for what the kernel does with a solid
   (a clearance, a section). The edge is exact: where two areas are joined or cut, their
   curves are cut where they cross, and each bit is kept or dropped by which side of the
   other area it is on. Nothing is read off a field at many places to find it, so an area
   costs by how many curves it has, not by how large it is.

   Every shape here is made of lines and arcs but the ellipse, which is drawn as arcs
   through its points, closer to it than [tolerance].

   An area is in the coordinates it is written in, whatever frame that is in: it is put
   where it is when it is laid on a board as copper (Circuit_board.region), in the frame
   that is written in. Joining two areas made in different frames is the design's to do
   in one frame. *)
module E = Expr
module G = Graph
module S = Sketch

type point = float * float

type t = {
  field : G.t;
  edge : S.span list;  (** its edge: every curve of it, the inside on its left *)
  value : point -> float;  (** how far a place is from it, below zero inside: what the field says *)
  made : made;
}

(* How an area was made, which is how it is grown: a shape of its own by the distance from
   its outline, half a plane by moving its line, and one made of two by growing the two. *)
and made = Shape of base * float | Half of point * float | Union of t * t | Inter of t * t | Sub of t * t

(* A shape as it was drawn: its outline, how far a place is from that, and its field. A
   shape grown is the same outline and a distance. *)
and base = { loop : S.span list; dist : point -> float; plain : G.t; mutable grown : (float * t) list  (** as it was grown before, by how much *) }

let flat = Circuit_copper.flat

(* The arcs an ellipse is drawn as come this close to it. *)
let tolerance = 1e-4

(* ---- Curves ---- *)

let turn = 2. *. Float.pi
let ( -- ) (ax, ay) (bx, by) = (ax -. bx, ay -. by)
let dot (ax, ay) (bx, by) = (ax *. bx) +. (ay *. by)
let cross (ax, ay) (bx, by) = (ax *. by) -. (ay *. bx)
let len a = sqrt (dot a a)

(* Two places are one within this; a curve shorter is none. *)
let hair = 1e-9

(* A place this far to either side of a curve says which side the inside is on. *)
let beside = 1e-6

let reversed (s : S.span) = { s with a = s.b; b = s.a; arc = Option.map (fun (c, ccw) -> (c, not ccw)) s.arc }
let length (s : S.span) = match s.arc with None -> len (s.b -- s.a) | Some _ -> S.radius s *. S.sweep s

(* How far round an arc a place of its circle is from the arc's start, the arc's own way:
   from 0 up to a whole turn. *)
let round (s : S.span) (cx, cy) ccw (px, py) =
  let a0 = Float.atan2 (snd s.a -. cy) (fst s.a -. cx) and a1 = Float.atan2 (py -. cy) (px -. cx) in
  let t = if ccw then a1 -. a0 else a0 -. a1 in
  t -. (turn *. Float.floor (t /. turn))

(* How far along a span a place on it is: 0 at its start, 1 at its end, and outside that
   for a place on its line or its circle that is not on the span. *)
let along_of (s : S.span) p =
  match s.arc with
  | None -> let d = s.b -- s.a in dot (p -- s.a) d /. dot d d
  | Some (c, ccw) ->
      let sweep = S.sweep s and t = round s c ccw p in
      (* past the end, the nearer way round is before the start *)
      (if t > sweep +. (0.5 *. (turn -. sweep)) then t -. turn else t) /. sweep

(* The box a span is in: an arc's by how far it goes, not its whole circle's. *)
let span_box (s : S.span) =
  let (ax, ay), (bx, by) = (s.a, s.b) in
  let lx = ref (Float.min ax bx) and ly = ref (Float.min ay by) and hx = ref (Float.max ax bx) and hy = ref (Float.max ay by) in
  (match s.arc with
   | None -> ()
   | Some ((cx, cy), ccw) ->
       let r = S.radius s and sweep = S.sweep s in
       List.iter
         (fun (ux, uy) ->
           let px = cx +. (r *. ux) and py = cy +. (r *. uy) in
           if round s (cx, cy) ccw (px, py) <= sweep then (lx := Float.min !lx px; ly := Float.min !ly py; hx := Float.max !hx px; hy := Float.max !hy py))
         [ (1., 0.); (0., 1.); (-1., 0.); (0., -1.) ]);
  ((!lx, !ly), (!hx, !hy))

(* The box some spans are in. *)
let box_of spans =
  List.fold_left
    (fun ((lx, ly), (hx, hy)) s -> let (x0, y0), (x1, y1) = span_box s in ((Float.min lx x0, Float.min ly y0), (Float.max hx x1, Float.max hy y1)))
    ((infinity, infinity), (neg_infinity, neg_infinity))
    spans

(* How far a place is from a span. An arc is taken to be a half turn at most, as every
   one in an outline is: a place is beside it where it is on the arc's side of the lines
   from the centre through its two ends. *)
let far (px, py) (s : S.span) =
  let (ax, ay), (bx, by) = (s.a, s.b) in
  match s.arc with
  | None ->
      let dx = bx -. ax and dy = by -. ay in
      let l2 = (dx *. dx) +. (dy *. dy) in
      let t = if l2 < 1e-300 then 0. else Float.max 0. (Float.min 1. ((((px -. ax) *. dx) +. ((py -. ay) *. dy)) /. l2)) in
      let qx = ax +. (t *. dx) -. px and qy = ay +. (t *. dy) -. py in
      sqrt ((qx *. qx) +. (qy *. qy))
  | Some ((cx, cy), ccw) ->
      let ux = ax -. cx and uy = ay -. cy and vx = bx -. cx and vy = by -. cy and wx = px -. cx and wy = py -. cy in
      let k = if ccw then 1. else -1. in
      if k *. ((ux *. wy) -. (uy *. wx)) >= 0. && k *. ((wx *. vy) -. (wy *. vx)) >= 0. then Float.abs (sqrt ((wx *. wx) +. (wy *. wy)) -. sqrt ((ux *. ux) +. (uy *. uy)))
      else (let ex = px -. ax and ey = py -. ay and fx = px -. bx and fy = py -. by in sqrt (Float.min ((ex *. ex) +. (ey *. ey)) ((fx *. fx) +. (fy *. fy))))

(* How often the line from a place towards +x crosses a span. A span that only touches the
   line does not cross it, and one that ends on it crosses by which way it goes from
   there: so a corner of an outline on the line is crossed once or not at all, never twice. *)
let crossed (px, py) (s : S.span) =
  let (ax, ay), (bx, by) = (s.a, s.b) in
  match s.arc with
  | None -> if ay > py <> (by > py) && ax +. ((py -. ay) /. (by -. ay) *. (bx -. ax)) > px then 1 else 0
  | Some ((cx, cy), ccw) ->
      let r = S.radius s in
      if py < cy -. r || py > cy +. r || px > cx +. r then 0
      else begin
        (* the arc in stretches that each go only up or only down: cut at its circle's top and bottom *)
        let sweep = S.sweep s and a0 = Float.atan2 (ay -. cy) (ax -. cx) and way = if ccw then 1. else -1. in
        let first = let t = if ccw then (0.5 *. Float.pi) -. a0 else a0 -. (0.5 *. Float.pi) in t -. (Float.pi *. Float.floor (t /. Float.pi)) in
        let reach = sqrt (Float.max 0. ((r *. r) -. ((py -. cy) *. (py -. cy)))) in
        let count = ref 0 in
        let stretch u0 y0 u1 y1 =
          if y0 > py <> (y1 > py) then begin
            let x = if cos (a0 +. (way *. 0.5 *. (u0 +. u1))) >= 0. then cx +. reach else cx -. reach in
            if x > px then incr count
          end
        in
        let rec go u0 y0 u =
          if u >= sweep -. 1e-12 then stretch u0 y0 sweep by
          else begin
            let y = if sin (a0 +. (way *. u)) > 0. then cy +. r else cy -. r in
            stretch u0 y0 u y;
            go u y (u +. Float.pi)
          end
        in
        go 0. ay (if first <= 1e-12 then first +. Float.pi else first);
        !count
      end

(* ---- Inside or out, of many curves ---- *)

(* Spans by the rows of the plane they pass through, so a place asks only those of its row. *)
type rows = { low : float; step : float; row : S.span array array }

let rows spans =
  let all = Array.of_list spans in
  let n = Array.length all in
  if n = 0 then { low = 0.; step = 1.; row = [| [||] |] }
  else begin
    let boxes = Array.map span_box all in
    let low = Array.fold_left (fun m ((_, y), _) -> Float.min m y) infinity boxes and high = Array.fold_left (fun m (_, (_, y)) -> Float.max m y) neg_infinity boxes in
    let count = max 1 (min 4096 (n / 4)) in
    let step = Float.max 1e-12 ((high -. low) /. float_of_int count) in
    let lists = Array.make count [] in
    let at y = max 0 (min (count - 1) (int_of_float (Float.floor ((y -. low) /. step)))) in
    Array.iteri (fun i ((_, y0), (_, y1)) -> for k = at y0 to at y1 do lists.(k) <- all.(i) :: lists.(k) done) boxes;
    { low; step; row = Array.map Array.of_list lists }
  end

(* Whether a place is inside an edge: where the line from it towards +x crosses the edge an
   odd number of times. Of an edge that closes, whichever way its curves run. *)
let inside_rows r ((_, py) as p) =
  let n = Array.length r.row in
  let k = int_of_float (Float.floor ((py -. r.low) /. r.step)) in
  let k = if k = n then n - 1 else k in
  k >= 0 && k < n && Array.fold_left (fun c s -> c + crossed p s) 0 r.row.(k) land 1 = 1

let inside_of spans = inside_rows (rows spans)

(* How far a place is from an edge, below zero inside it. Of an edge of many curves, a
   place asks only those that can be the nearest to somewhere in its cell of the edge's
   box: those no further from the cell's middle than the nearest is, and the cell across.
   A cell's are found when a place in it first asks. *)
let distance_of spans =
  let all = Array.of_list spans and r = rows spans in
  let least among p = Array.fold_left (fun m s -> Float.min m (far p s)) infinity among in
  if Array.length all <= 24 then fun p -> let d = least all p in if inside_rows r p then -.d else d
  else begin
    let (lx, ly), (hx, hy) = box_of spans and k = 32 in
    let wx = Float.max 1e-9 (hx -. lx) /. float_of_int k and wy = Float.max 1e-9 (hy -. ly) /. float_of_int k in
    let across = sqrt ((wx *. wx) +. (wy *. wy)) in
    let near = Array.make (k * k) None in
    fun ((px, py) as p) ->
      let i = int_of_float (Float.floor ((px -. lx) /. wx)) and j = int_of_float (Float.floor ((py -. ly) /. wy)) in
      let d =
        if i < 0 || i >= k || j < 0 || j >= k then least all p
        else
          let among =
            match near.((j * k) + i) with
            | Some among -> among
            | None ->
                let middle = (lx +. ((float_of_int i +. 0.5) *. wx), ly +. ((float_of_int j +. 0.5) *. wy)) in
                let each = Array.map (far middle) all in
                let nearest = Array.fold_left Float.min infinity each in
                let among = Array.of_list (List.filteri (fun n _ -> each.(n) <= nearest +. across) spans) in
                near.((j * k) + i) <- Some among;
                among
          in
          least among p
      in
      if inside_rows r p then -.d else d
  end

(* ---- Where curves cross ---- *)

(* Whether a place of an arc's circle is on the arc, its ends and a hair past them included. *)
let on_arc (s : S.span) c ccw p =
  let t = round s c ccw p and slack = hair /. Float.max 1e-9 (S.radius s) in
  t <= S.sweep s +. slack || t >= turn -. slack

(* The places two spans cross or touch end to side. Two that lie along each other cross
   nowhere here: each is cut at the other's ends instead ([cut]). *)
let meet (s : S.span) (o : S.span) =
  let line_arc (l : S.span) (k : S.span) (c, ccw) =
    let d = l.b -- l.a and f = l.a -- c and r = S.radius k in
    let a = dot d d and b = dot f d in
    let under = (b *. b) -. (a *. (dot f f -. (r *. r))) in
    if under < 0. || a < 1e-300 then []
    else
      let slack = hair /. sqrt a in
      List.filter_map
        (fun t -> if t >= -.slack && t <= 1. +. slack then (let p = (fst l.a +. (t *. fst d), snd l.a +. (t *. snd d)) in if on_arc k c ccw p then Some p else None) else None)
        (let q = sqrt under in if q <= 0. then [ -.b /. a ] else [ (-.b -. q) /. a; (-.b +. q) /. a ])
  in
  match (s.arc, o.arc) with
  | None, None ->
      let d = s.b -- s.a and e = o.b -- o.a in
      let den = cross d e in
      if Float.abs den <= 1e-12 *. len d *. len e then []
      else
        let t = cross (o.a -- s.a) e /. den and u = cross (o.a -- s.a) d /. den in
        let st = hair /. len d and su = hair /. len e in
        if t >= -.st && t <= 1. +. st && u >= -.su && u <= 1. +. su then [ (fst s.a +. (t *. fst d), snd s.a +. (t *. snd d)) ] else []
  | None, Some arc -> line_arc s o arc
  | Some arc, None -> line_arc o s arc
  | Some (c, ccw), Some (c', ccw') ->
      let r = S.radius s and r' = S.radius o in
      let d = c' -- c in
      let l = len d in
      if l < 1e-12 || l > r +. r' || l < Float.abs (r -. r') then []
      else
        let a = ((r *. r) -. (r' *. r') +. (l *. l)) /. (2. *. l) in
        let h = sqrt (Float.max 0. ((r *. r) -. (a *. a))) in
        let ux = fst d /. l and uy = snd d /. l in
        let mx = fst c +. (a *. ux) and my = snd c +. (a *. uy) in
        List.filter (fun p -> on_arc s c ccw p && on_arc o c' ccw' p) (if h <= 0. then [ (mx, my) ] else [ (mx -. (h *. uy), my +. (h *. ux)); (mx +. (h *. uy), my -. (h *. ux)) ])

(* Spans cut where others cross them or end on them: the bits between, each a span of the
   same line or circle. *)
let cut (mine : S.span list) (others : S.span list) =
  let others = Array.of_list others in
  let boxes = Array.map span_box others in
  List.concat_map
    (fun (s : S.span) ->
      let (lx, ly), (hx, hy) = span_box s and whole = length s in
      let cuts = ref [] in
      let add p = let t = along_of s p in if t *. whole > hair && (1. -. t) *. whole > hair then cuts := (t, p) :: !cuts in
      Array.iteri
        (fun i (o : S.span) ->
          let (ox, oy), (px, py) = boxes.(i) in
          if o != s && ox <= hx +. hair && px >= lx -. hair && oy <= hy +. hair && py >= ly -. hair then begin
            List.iter add (meet s o);
            if far o.a s <= hair then add o.a;
            if far o.b s <= hair then add o.b
          end)
        others;
      match List.sort compare !cuts with
      | [] -> [ s ]
      | cuts ->
          let rec bits (t0, from) = function
            | [] -> if (1. -. t0) *. whole > hair then [ { s with a = from; b = s.b } ] else []
            | (t, p) :: rest -> if (t -. t0) *. whole > hair then { s with a = from; b = p } :: bits (t, p) rest else bits (t0, from) rest
          in
          bits (0., s.a) cuts)
    mine

(* A span's middle, and the two places a little to its left and its right there. *)
let sides (s : S.span) =
  let m = S.along s 0.5 in
  let tx, ty = S.tangent s m in
  (m, (fst m -. (beside *. ty), snd m +. (beside *. tx)), (fst m +. (beside *. ty), snd m -. (beside *. tx)))

(* Of some bits of curve, those that are an edge of what [inside] says is inside, each
   turned so the inside is on its left. *)
let edge_of inside bits =
  List.filter_map (fun s -> let _, left, right = sides s in match (inside left, inside right) with true, false -> Some s | false, true -> Some (reversed s) | _ -> None) bits

(* ---- Shapes ---- *)

(* An arc is at most a half turn here, as in a sketch: a longer one is cut in two. *)
let halved spans = List.concat_map (fun (s : S.span) -> if s.arc <> None && S.sweep s > Float.pi +. 1e-9 then (let m = S.along s 0.5 in [ { s with b = m }; { s with a = m } ]) else [ s ]) spans

(* A shape of an outline of its own, the inside on the left of every curve of it. *)
let shape field loop =
  let loop = halved loop in
  let dist = distance_of loop in
  { field; edge = loop; value = dist; made = Shape ({ loop; dist; plain = field; grown = [] }, 0.) }

let of_sketch (s : S.t) = shape (flat (fun () -> S.field s)) (Array.to_list s)

(* An area from its edge, however it was made: for one that is a board's already. Its
   curves need not have the inside on their left; they are turned so here. *)
let of_edge field spans =
  let spans = halved spans in
  let inside = inside_of spans in
  shape field (edge_of inside spans)

(* An outline through places, either way round. *)
let polygon points = of_sketch (S.polygon ~name:(fun _ -> "edge") points)

(* The whole circle as two half turns. *)
let circle_spans (cx, cy) r = [ { S.name = "edge"; a = (cx +. r, cy); b = (cx -. r, cy); arc = Some ((cx, cy), true) }; { S.name = "edge"; a = (cx -. r, cy); b = (cx +. r, cy); arc = Some ((cx, cy), true) } ]

let disc (cx, cy) r =
  let field = flat (fun () -> Solid.cylinder "disc" (cx, cy) r) and loop = circle_spans (cx, cy) r in
  let dist (px, py) = len (px -. cx, py -. cy) -. r in
  { field; edge = loop; value = dist; made = Shape ({ loop; dist; plain = field; grown = [] }, 0.) }

(* What is within r of the line from a to b. *)
let capsule a b r = match Circuit_copper.form_outline (Circuit_copper.stadium a b r) with Some s -> of_sketch s | None -> disc a r

(* A rectangle about a centre, [half] its two half sides, its corners rounded to [corner],
   turned by [turn] degrees. *)
let box ?(turn = 0.) ?(corner = 0.) centre (hx, hy) =
  match Circuit_copper.form_outline (Circuit_copper.rounded centre (2. *. hx) (2. *. hy) corner turn) with Some s -> of_sketch s | None -> disc centre hx

(* Where a line through [at] leaves on its left, going the way [heading] (degrees
   counter-clockwise from x): half the plane. Its edge is the line, a long way either
   side, closed a long way off on the inside, so it is an outline as another is. *)
let half (px, py) heading =
  let a = heading *. Float.pi /. 180. in
  let tx = cos a and ty = sin a in
  (* the inside is to the left: -(the left normal . (p - at)) *)
  let field = flat (fun () -> G.piece "half" (E.neg (E.add (E.mul (E.const (-.ty)) (E.sub E.x (E.const px))) (E.mul (E.const tx) (E.sub E.y (E.const py)))))) in
  let far = 1000. in
  let p1 = (px -. (far *. tx), py -. (far *. ty)) and p2 = (px +. (far *. tx), py +. (far *. ty)) in
  let p3 = (fst p2 -. (far *. ty), snd p2 +. (far *. tx)) and p4 = (fst p1 -. (far *. ty), snd p1 +. (far *. tx)) in
  let line a b = { S.name = "edge"; a; b; arc = None } in
  let value (x, y) = (ty *. (x -. px)) -. (tx *. (y -. py)) in
  { field; edge = [ line p1 p2; line p2 p3; line p3 p4; line p4 p1 ]; value; made = Half ((px, py), heading) }

(* The circle through three places: its centre. *)
let through (ax, ay) (bx, by) (cx, cy) =
  let d = 2. *. ((ax *. (by -. cy)) +. (bx *. (cy -. ay)) +. (cx *. (ay -. by))) in
  let a2 = (ax *. ax) +. (ay *. ay) and b2 = (bx *. bx) +. (by *. by) and c2 = (cx *. cx) +. (cy *. cy) in
  (((a2 *. (by -. cy)) +. (b2 *. (cy -. ay)) +. (c2 *. (ay -. by))) /. d, ((a2 *. (cx -. bx)) +. (b2 *. (ax -. cx)) +. (c2 *. (bx -. ax))) /. d)

(* An ellipse about a centre, its half axes [rx] and [ry], turned by [turn] degrees: as
   arcs, each through three of its places, as many as keep every arc within [tolerance]. *)
let ellipse ?(turn = 0.) (cx, cy) rx ry =
  let c = cos (turn *. Float.pi /. 180.) and s = sin (turn *. Float.pi /. 180.) in
  let at t = let x = rx *. cos t and y = ry *. sin t in (cx +. (c *. x) -. (s *. y), cy +. (s *. x) +. (c *. y)) in
  let off (ox, oy) r (px, py) = Float.abs (sqrt (((px -. ox) ** 2.) +. ((py -. oy) ** 2.)) -. r) in
  let arcs n =
    List.init n (fun i ->
        let t0 = 2. *. Float.pi *. float_of_int i /. float_of_int n and t1 = 2. *. Float.pi *. float_of_int (i + 1) /. float_of_int n in
        let a = at t0 and m = at (0.5 *. (t0 +. t1)) and b = at t1 in
        let o = through a m b in
        let r = sqrt (((fst a -. fst o) ** 2.) +. ((snd a -. snd o) ** 2.)) in
        (* how far from the ellipse between the three places *)
        let worst = List.fold_left (fun w k -> Float.max w (off o r (at (t0 +. ((t1 -. t0) *. k))))) 0. [ 0.125; 0.25; 0.375; 0.625; 0.75; 0.875 ] in
        ({ S.name = "edge"; a; b; arc = Some (o, true) }, worst))
  in
  let rec fine n = let spans = arcs n in if n >= 4096 || List.for_all (fun (_, w) -> w <= tolerance) spans then List.map fst spans else fine (2 * n) in
  of_sketch (S.make (fine 16))

(* The ellipse through [p0] and [p1] that leaves them towards [q], as full as [w], which is
   more than 0 and less than 1: the unit circle's places (w, s), (w, -s) and (1/w, 0), where
   its tangents at the first two meet, taken to p0, p1 and q. *)
let conic (p0x, p0y) (qx, qy) (p1x, p1y) w =
  let s = sqrt (1. -. (w *. w)) and u0 = (1. /. w) -. w in
  let ux = qx -. p0x and uy = qy -. p0y and vx = p1x -. p0x and vy = p1y -. p0y in
  let a00 = (ux /. u0) -. (vx /. (2. *. u0)) and a01 = -.vx /. (2. *. s) and a10 = (uy /. u0) -. (vy /. (2. *. u0)) and a11 = -.vy /. (2. *. s) in
  let tx = p0x -. ((a00 *. w) +. (a01 *. s)) and ty = p0y -. ((a10 *. w) +. (a11 *. s)) in
  let m00 = (a00 *. a00) +. (a01 *. a01) and m01 = (a00 *. a10) +. (a01 *. a11) and m11 = (a10 *. a10) +. (a11 *. a11) in
  let th = 0.5 *. Float.atan2 (2. *. m01) (m00 -. m11) in
  let c = cos th and sn = sin th in
  let l0 = (m00 *. c *. c) +. (2. *. m01 *. c *. sn) +. (m11 *. sn *. sn) and l1 = (m00 *. sn *. sn) -. (2. *. m01 *. c *. sn) +. (m11 *. c *. c) in
  ellipse ~turn:(th *. 180. /. Float.pi) (tx, ty) (sqrt l0) (sqrt l1)

(* ---- Areas from areas ---- *)

type how = Join | Share | Less

(* The edge of two areas joined, shared or one less the other: each one's curves cut where
   the other's cross them, and of the bits, those the other area leaves an edge. A bit of
   the first is an edge where the second is not in the way: outside it, for a join or a
   cut; inside it, for what they share. Where the two run along each other the bit is
   asked on both sides, once, as the first's. *)
let edge_made how a b =
  let inside p = let ia = a.value p < 0. and ib = b.value p < 0. in match how with Join -> ia || ib | Share -> ia && ib | Less -> ia && not ib in
  let along = 0.1 *. beside in
  (* a bit of the one that is nowhere near the other's box is outside the other *)
  let clear_of ((lx, ly), (hx, hy)) (s : S.span) = let (x0, y0), (x1, y1) = span_box s in x0 > hx +. beside || x1 < lx -. beside || y0 > hy +. beside || y1 < ly -. beside in
  let box_a = box_of a.edge and box_b = box_of b.edge in
  let mine =
    List.filter_map
      (fun s ->
        if clear_of box_b s then (match how with Join | Less -> Some s | Share -> None)
        else
          let m, left, right = sides s in
          let v = b.value m in
          if Float.abs v <= along then (match (inside left, inside right) with true, false -> Some s | false, true -> Some (reversed s) | _ -> None)
          else if (match how with Join | Less -> v > 0. | Share -> v < 0.) then Some s
          else None)
      (cut a.edge b.edge)
  and theirs =
    List.filter_map
      (fun s ->
        if clear_of box_a s then (match how with Join -> Some s | Share | Less -> None)
        else
          let m, _, _ = sides s in
          let v = a.value m in
          if Float.abs v <= along then None
          else match how with Join -> if v > 0. then Some s else None | Share -> if v < 0. then Some s else None | Less -> if v < 0. then Some (reversed s) else None)
      (cut b.edge a.edge)
  in
  mine @ theirs

let union a b = { field = flat (fun () -> G.union a.field b.field); edge = edge_made Join a b; value = (fun p -> Float.min (a.value p) (b.value p)); made = Union (a, b) }
let inter a b = { field = flat (fun () -> G.intersection a.field b.field); edge = edge_made Share a b; value = (fun p -> Float.max (a.value p) (b.value p)); made = Inter (a, b) }
let sub a b = { field = flat (fun () -> G.subtract a.field b.field); edge = edge_made Less a b; value = (fun p -> Float.max (a.value p) (-.b.value p)); made = Sub (a, b) }
(* Many joined: two by two, then those two by two, so each is asked against few. *)
let rec union_all = function
  | [] -> invalid_arg "Area.union_all: no areas"
  | [ only ] -> only
  | many ->
      let rec pairs = function a :: b :: rest -> union a b :: pairs rest | rest -> rest in
      union_all (pairs many)

(* ---- An edge as loops ---- *)

(* An area's edge as closed loops, each a run of its curves end to end, the inside on the
   left: round the area counter-clockwise, round a hole in it clockwise. Ends are joined
   where they are within [joint] of each other. What joins into no loop is given apart. *)
let loops ?(joint = 1e-6) spans =
  let all = Array.of_list spans in
  let n = Array.length all in
  let cell = 4. *. joint in
  let key (x, y) = (int_of_float (Float.floor (x /. cell)), int_of_float (Float.floor (y /. cell))) in
  let starts = Hashtbl.create (2 * n) in
  Array.iteri (fun i (s : S.span) -> Hashtbl.add starts (key s.a) i) all;
  let used = Array.make n false in
  (* the unused span that starts nearest a place, within the joint *)
  let next (x, y) =
    let i0, j0 = key (x, y) in
    let best = ref None in
    for i = i0 - 1 to i0 + 1 do
      for j = j0 - 1 to j0 + 1 do
        List.iter (fun k -> if not used.(k) then (let d = len ((x, y) -- all.(k).a) in if d <= joint && (match !best with Some (_, e) -> d < e | None -> true) then best := Some (k, d))) (Hashtbl.find_all starts (i, j))
      done
    done;
    Option.map fst !best
  in
  let closed = ref [] and loose = ref [] in
  for i = 0 to n - 1 do
    if not used.(i) then begin
      used.(i) <- true;
      let from = all.(i).a in
      let rec run acc (s : S.span) =
        if len (s.b -- from) <= joint then closed := List.rev acc :: !closed
        else match next s.b with Some k -> used.(k) <- true; run (all.(k) :: acc) all.(k) | None -> loose := List.rev acc :: !loose
      in
      run [ all.(i) ] all.(i)
    end
  done;
  (List.rev !closed, List.rev !loose)

(* Grown by [d], or below zero moved in: every place within d of it, as its field less d
   says. A shape of its own is grown from its outline: the curve d beside each of its
   curves, and at each corner that turns away from that side an arc about the corner from
   the one to the next; cut where they cross, those kept that are d from the outline. Half
   a plane's line is moved. An area made of two is the two grown, the one cut away grown
   the other way: which is the same field. *)
let rec grow d a =
  if Float.abs d < 1e-12 then a
  else
    match a.made with
    | Half ((px, py), heading) ->
        let h = heading *. Float.pi /. 180. in
        half (px +. (d *. sin h), py -. (d *. cos h)) heading
    | Union (x, y) -> union (grow d x) (grow d y)
    | Inter (x, y) -> inter (grow d x) (grow d y)
    | Sub (x, y) -> sub (grow d x) (grow (-.d) y)
    | Shape (base, by) -> (
        let d = by +. d in
        match List.find_opt (fun (e, _) -> Float.abs (e -. d) < 1e-12) base.grown with
        | Some (_, grown) -> grown
        | None ->
            let n = Float.abs d in
            (* to the right of the way a curve runs, which is outwards, by d *)
            let right (tx, ty) (px, py) = (px +. (d *. ty), py -. (d *. tx)) in
            let moved (s : S.span) =
              match s.arc with
              | None -> let t = S.tangent s s.a in [ { s with a = right t s.a; b = right t s.b } ]
              | Some ((ox, oy), ccw) ->
                  let r = S.radius s in
                  (* outwards is away from the centre of one that turns counter-clockwise *)
                  let r' = if ccw then r +. d else r -. d in
                  let at (px, py) = (ox +. ((px -. ox) *. r' /. r), oy +. ((py -. oy) *. r' /. r)) in
                  if r' > hair then [ { s with a = at s.a; b = at s.b } ] else []
            in
            (* at a corner: outwards where the outline turns left, inwards where it turns right *)
            let corner (s : S.span) (s' : S.span) =
              let t = S.tangent s s.b and t' = S.tangent s' s'.a in
              let turned = cross t t' in
              if (d > 0. && turned > 1e-12) || (d < 0. && turned < -1e-12) then [ { S.name = "edge"; a = right t s.b; b = right t' s.b; arc = Some (s.b, d > 0.) } ] else []
            in
            let closed, loose = loops base.loop in
            let beside_it =
              List.concat_map moved base.loop
              @ List.concat_map (fun run -> let run = Array.of_list run in let k = Array.length run in List.concat (List.init k (fun i -> corner run.(i) run.((i + 1) mod k)))) closed
              @ List.concat_map (fun run -> List.concat_map (fun (s : S.span) -> circle_spans s.a n @ circle_spans s.b n) run) loose
            in
            let value p = base.dist p -. d in
            (* a bit is kept where its middle is d from the outline, and then by its two sides *)
            let bits = List.filter (fun s -> let m, _, _ = sides s in Float.abs (value m) <= 0.1 *. beside) (cut beside_it beside_it) in
            let edge = edge_of (fun p -> value p < 0.) bits in
            (* two curves beside the outline may lie along each other: one bit of them is the edge *)
            let seen = Hashtbl.create 64 in
            let key (s : S.span) = let m = S.along s 0.5 in (Float.round (fst m *. 1e7), Float.round (snd m *. 1e7), Float.round (fst s.a *. 1e7), Float.round (snd s.a *. 1e7)) in
            let edge = List.filter (fun s -> let k = key s in if Hashtbl.mem seen k then false else (Hashtbl.replace seen k (); true)) edge in
            let grown = { field = flat (fun () -> G.offset d base.plain); edge; value; made = Shape (base, d) } in
            base.grown <- (d, grown) :: base.grown;
            grown)

(* How far inside an area a place is: below zero outside. *)
let depth a p = -.a.value p

(* The box an area is in. *)
let box_in a = box_of a.edge

(* Twice the area a closed run of curves goes round: above zero counter-clockwise. *)
let twice_area loop =
  List.fold_left
    (fun sum (s : S.span) -> sum +. cross s.a s.b +. match s.arc with None -> 0. | Some (_, ccw) -> let t = S.sweep s and r = S.radius s in (if ccw then 1. else -1.) *. r *. r *. (t -. sin t))
    0. loop

(* Loops with holes in them as outlines with none: each hole joined to what is round it
   by a slit, a line gone along once each way, from the hole's place furthest towards +x
   straight on to the first curve it meets. So an area with openings is one outline that
   can be filled as it is, with nothing taken out of it afterwards. Each loop that goes
   round its inside counter-clockwise is an outline; one that goes clockwise is a hole,
   of the smallest outline it is in. *)
let slit closed =
  let line a b = { S.name = "slit"; a; b; arc = None } in
  (* a loop's place furthest towards +x, and the loop from there round to there *)
  let from_east loop =
    let all = Array.of_list loop in
    let best = ref (neg_infinity, 0., 0, 0) in
    Array.iteri
      (fun i (s : S.span) ->
        let take (x, y) where = let bx, _, _, _ = !best in if x > bx then best := (x, y, i, where) in
        take s.a 0;
        match s.arc with
        | Some ((cx, cy), ccw) -> let r = S.radius s in let e = (cx +. r, cy) in if round s (cx, cy) ccw e < S.sweep s && len (e -- s.a) > hair && len (e -- s.b) > hair then take e 1
        | None -> ())
      all;
    let x, y, i, where = !best in
    let n = Array.length all in
    let after = List.init (n - 1) (fun k -> all.((i + 1 + k) mod n)) in
    ((x, y), if where = 0 then (all.(i) :: after) else ({ (all.(i)) with a = (x, y) } :: after) @ [ { (all.(i)) with b = (x, y) } ])
  in
  let join outline ((px, py), hole) =
    (* where the line from there towards +x first meets the outline: the curve, and the place *)
    let all = Array.of_list outline in
    let best = ref None in
    Array.iteri
      (fun i (s : S.span) ->
        let take x = if x > px +. hair && (match !best with Some (bx, _) -> x < bx | None -> true) then best := Some (x, i) in
        let (ax, ay), (bx, by) = (s.a, s.b) in
        match s.arc with
        | None -> if ay <> by && (ay -. py) *. (by -. py) <= 0. then take (ax +. ((py -. ay) /. (by -. ay) *. (bx -. ax)))
        | Some ((cx, cy), ccw) ->
            let r = S.radius s and dy = py -. cy in
            if Float.abs dy < r then begin
              let reach = sqrt ((r *. r) -. (dy *. dy)) in
              List.iter (fun x -> if round s (cx, cy) ccw (x, py) <= S.sweep s then take x) [ cx -. reach; cx +. reach ]
            end)
      all;
    match !best with
    | None -> outline
    | Some (x, i) ->
        let q = (x, py) and s = all.(i) in
        let before = Array.to_list (Array.sub all 0 i) and after = Array.to_list (Array.sub all (i + 1) (Array.length all - i - 1)) in
        let before, after =
          if len (q -- s.a) <= hair then (before, s :: after) else if len (q -- s.b) <= hair then (before @ [ s ], after) else (before @ [ { s with b = q } ], { s with a = q } :: after)
        in
        before @ [ line q (px, py) ] @ hole @ [ line (px, py) q ] @ after
  in
  let outlines, holes = List.partition (fun l -> twice_area l > 0.) closed in
  let outlines = List.map (fun l -> (l, inside_of l, twice_area l, ref [])) outlines in
  List.iter
    (fun hole ->
      let at = S.along (List.hd hole) 0.5 in
      let round_it = List.fold_left (fun best ((_, inside, area, _) as o) -> if inside at && (match best with Some (_, _, a, _) -> area < a | None -> true) then Some o else best) None outlines in
      match round_it with Some (_, _, _, mine) -> mine := from_east hole :: !mine | None -> ())
    holes;
  (* the hole furthest towards +x first: the line from a later one can only meet the outline or one already joined *)
  List.map (fun (outline, _, _, mine) -> List.fold_left join outline (List.sort (fun ((a, _), _) ((b, _), _) -> compare b a) !mine)) outlines
