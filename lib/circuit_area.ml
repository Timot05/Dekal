(* Areas of a board's plane: shapes made from others by joining, cutting, keeping what
   two share and growing, as a touch electrode is: its window, cut by lines into sectors,
   less a band, and a quarter of a millimetre inside that.

   An area is a field of the kernel's, below zero inside, read in the plane (whatever z
   is), and the curves its edge may be made of: lines and arcs. The field says which
   bits of those curves are its edge (Circuit_loops traces it, as a pour's), so the edge
   is exact, and is lines and arcs as the files a board is made from want it. Every
   shape here is made of lines and arcs but the ellipse, which is drawn as arcs through
   its points, closer to it than [tolerance].

   An area is in the coordinates it is written in, whatever frame that is in: it is put
   where it is when it is laid on a board as copper (Circuit_board.region), in the frame
   that is written in. Joining two areas made in different frames is the design's to do
   in one frame. *)
module E = Expr
module G = Graph
module S = Sketch

type t = { field : G.t; edge : S.span list }

let flat = Circuit_copper.flat

(* The arcs an ellipse is drawn as come this close to it. *)
let tolerance = 1e-4

let of_sketch (s : S.t) = { field = flat (fun () -> S.field s); edge = Array.to_list s }

(* An outline through places, either way round. *)
let polygon points = of_sketch (S.polygon ~name:(fun _ -> "edge") points)

(* The whole circle as two half turns. *)
let circle_spans (cx, cy) r = [ { S.name = "edge"; a = (cx +. r, cy); b = (cx -. r, cy); arc = Some ((cx, cy), true) }; { S.name = "edge"; a = (cx -. r, cy); b = (cx +. r, cy); arc = Some ((cx, cy), true) } ]

let disc (cx, cy) r = { field = flat (fun () -> Solid.cylinder "disc" (cx, cy) r); edge = circle_spans (cx, cy) r }

(* What is within r of the line from a to b. *)
let capsule a b r = match (Circuit_copper.stadium a b r).outline with Some s -> of_sketch s | None -> disc a r

(* A rectangle about a centre, [half] its two half sides, its corners rounded to [corner],
   turned by [turn] degrees. *)
let box ?(turn = 0.) ?(corner = 0.) centre (hx, hy) =
  match Circuit_copper.rounded centre (2. *. hx) (2. *. hy) corner turn with { outline = Some s; _ } -> of_sketch s | _ -> disc centre hx

(* Where a line through [at] leaves on its left, going the way [heading] (degrees
   counter-clockwise from x): half the plane. Its edge is the line, a long way either side. *)
let half (px, py) heading =
  let a = heading *. Float.pi /. 180. in
  let tx = cos a and ty = sin a in
  (* the inside is to the left: -(the left normal . (p - at)) *)
  let field = flat (fun () -> G.piece "half" (E.neg (E.add (E.mul (E.const (-.ty)) (E.sub E.x (E.const px))) (E.mul (E.const tx) (E.sub E.y (E.const py)))))) in
  let far = 1000. in
  { field; edge = [ { S.name = "edge"; a = (px -. (far *. tx), py -. (far *. ty)); b = (px +. (far *. tx), py +. (far *. ty)); arc = None } ] }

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

let union a b = { field = flat (fun () -> G.union a.field b.field); edge = a.edge @ b.edge }
let inter a b = { field = flat (fun () -> G.intersection a.field b.field); edge = a.edge @ b.edge }
let sub a b = { field = flat (fun () -> G.subtract a.field b.field); edge = a.edge @ b.edge }
let union_all = function [] -> invalid_arg "Area.union_all: no areas" | first :: rest -> List.fold_left union first rest

(* Grown by [d], or below zero moved in. Its edge may be [d] from any curve it was made of,
   on either side, or round any of their ends. *)
let grow d a =
  let n = Float.abs d in
  let beside (s : S.span) =
    (match s.arc with
     | None ->
         let (ax, ay), (bx, by) = (s.a, s.b) in
         let l = sqrt (((bx -. ax) ** 2.) +. ((by -. ay) ** 2.)) in
         let nx = -.(by -. ay) /. l *. n and ny = (bx -. ax) /. l *. n in
         [ { s with a = (ax +. nx, ay +. ny); b = (bx +. nx, by +. ny) }; { s with a = (ax -. nx, ay -. ny); b = (bx -. nx, by -. ny) } ]
     | Some ((ox, oy), ccw) ->
         let r = S.radius s in
         let at (px, py) k = (ox +. ((px -. ox) *. k), oy +. ((py -. oy) *. k)) in
         { s with a = at s.a ((r +. n) /. r); b = at s.b ((r +. n) /. r); arc = Some ((ox, oy), ccw) }
         :: (if r -. n > 1e-9 then [ { s with a = at s.a ((r -. n) /. r); b = at s.b ((r -. n) /. r); arc = Some ((ox, oy), ccw) } ] else []))
    @ circle_spans s.a n
  in
  { field = flat (fun () -> G.offset d a.field); edge = (if n < 1e-12 then a.edge else List.concat_map beside a.edge) }

(* How far inside an area a place is: below zero outside. Asked of many places, it is
   worked out once: [depth a] once, then the function it gives for each place. *)
let depth a =
  let p = Prog.compile a.field in
  let c = Prog.ctx p and whole = Prog.whole p in
  fun (x, y) -> -.Prog.value p c whole [| x; y; 0. |]
