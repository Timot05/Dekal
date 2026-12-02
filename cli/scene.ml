(* What the page asks of a model that is open, answered from the file the command wrote
   for it (_dekal/open/<model>.model): how it is drawn, and what a ray through it hits.
   Each is one run of the command, printed as JSON: the page holds no model and no kernel. *)
open Dekal

let num v = Json.Num v
let int v = Json.Num (float_of_int v)
let vec a = Json.Arr (Array.to_list (Array.map num a))

(* What of a model is shown: the whole of it, or with [solo] its feature of that id alone;
   and in that, the features [hidden] taken out, with all made inside them. On the
   command line, "3" or "3:5,8" (feature 3 alone, without 5 and 8); "0" is the whole. *)
type view = { solo : int; hidden : int list }

let view_of s =
  let wrong () = failwith "a view is <feature> or <feature>:<hidden>,<hidden>" in
  let id v = match int_of_string_opt v with Some f when f >= 0 -> f | _ -> wrong () in
  let ids s = List.filter (( <> ) 0) (List.map id (List.filter (( <> ) "") (String.split_on_char ',' s))) in
  match String.split_on_char ':' s with
  | [ solo ] -> { solo = id solo; hidden = [] }
  | [ solo; hidden ] -> { solo = id solo; hidden = List.sort_uniq compare (ids hidden) }
  | _ -> wrong ()

(* Where the gates' table of what is shown is written: Place's file for the feature
   alone, its name followed by the features taken out (music.plexi.graph.0-5-8.gates). *)
let gates name view =
  let at = Place.gates name view.solo in
  if view.hidden = [] then at else Filename.remove_extension at ^ String.concat "" (List.map (Printf.sprintf "-%d") view.hidden) ^ ".gates"

(* Nodes made in this run are numbered above every node of the model read back, whose
   numbers were given in the run that built it: the compiler knows a node by its number. *)
let numbered_above (graph : Graph.t) =
  let seen = Hashtbl.create 256 and seen_e = Hashtbl.create 256 in
  let rec expr (e : Expr.t) =
    if not (Hashtbl.mem seen_e e.id) then begin
      Hashtbl.replace seen_e e.id ();
      Expr.counter := max !Expr.counter e.id;
      match e.node with Expr.U (_, a) -> expr a | B (_, a, b) -> expr a; expr b | X _ | K _ | Slot _ -> ()
    end
  in
  let rec go (g : Graph.t) =
    if not (Hashtbl.mem seen g.id) then begin
      Hashtbl.replace seen g.id ();
      Graph.counter := max !Graph.counter g.id;
      match g.node with Graph.Piece p -> expr p.field | Apply a -> expr a.formula; Array.iter go a.inputs | Select s -> go s.guard; go s.le; go s.gt | Copy c -> go c.shape
    end
  in
  go graph

(* Whether a feature is gone from what is shown without the features [hidden]: one of
   them, or made inside one. A feature shown alone is shown though one around it is
   taken out. *)
let gone (m : Emit.t) ~solo hidden =
  let parent f = match List.find_opt (fun (x : Graph.feature) -> x.fid = f) m.built.features with Some x -> x.parent | None -> 0 in
  let memo = Hashtbl.create 64 in
  let rec gone f =
    match Hashtbl.find_opt memo f with
    | Some v -> v
    | None ->
        let v = f <> 0 && f <> solo && (List.mem f hidden || gone (parent f)) in
        Hashtbl.replace memo f v;
        v
  in
  gone

(* The graph without the features [hidden]: where a node of one that is gone is first
   reached, it is nothing, a field far outside everything, and what is above it is made
   again over that. A union then has one part fewer, a cut does not cut, and a body cut
   into is gone with its cuts. *)
(* [again]: where a copy is made again, over a shape with something gone from it, it is
   another node: its number is put here with the number of the copy it was. *)
let without ?again (m : Emit.t) ~solo hidden (graph : Graph.t) =
  if hidden = [] then graph
  else begin
    numbered_above m.built.graph;
    let gone = gone m ~solo hidden in
    let nothing = Graph.raw_piece "" (Expr.const Joined.far) in
    let memo = Hashtbl.create 256 in
    let rec go (g : Graph.t) =
      match Hashtbl.find_opt memo g.id with
      | Some v -> v
      | None ->
          let v =
            if gone g.feature then nothing
            else
              match g.node with
              | Piece _ -> g
              | Apply a ->
                  let inputs = Array.map go a.inputs in
                  if Array.for_all2 ( == ) inputs a.inputs then g else { (Graph.raw_apply ~naming:a.naming ~lip:g.lip a.formula (Array.to_list inputs)) with feature = g.feature }
              | Select s ->
                  let guard = go s.guard and le = go s.le and gt = go s.gt in
                  if guard == s.guard && le == s.le && gt == s.gt then g else { (Graph.select ~jump:s.step ~smooth:s.smooth ~guard ~le ~gt ()) with feature = g.feature }
              | Copy c ->
                  (* what is gone from the shape is gone from every copy of it *)
                  let shape = go c.shape in
                  if shape == c.shape then g else (let made = Graph.again g shape in Option.iter (fun t -> Hashtbl.replace t made.id g.id) again; made)
          in
          Hashtbl.replace memo g.id v;
          v
    in
    go graph
  end

(* The model as it was last built, and the graph to show. *)
let shown name view =
  let m = try Emit.read ~kernel:(Place.kernel ()) (Place.model name) with Sys_error _ -> failwith (Printf.sprintf "%s is not open: dekal view %s" name name) in
  let graph = if view.solo = 0 then m.built.graph else match List.find_opt (fun (f : Graph.feature) -> f.fid = view.solo) m.built.features with Some { result = Some g; _ } -> g | _ -> failwith "no such feature" in
  (m, without m ~solo:view.solo view.hidden graph)

(* A view as the page draws it: the model, the graph, its program and its bodies. The
   page takes a body out of the picture by a switch (Joined), so a feature is taken out of
   the graph here only where that is not all there is to it: where, taken out alone, it
   leaves a body other than it was. The view comes back with those features alone
   hidden; the page switches off the bodies the rest take out. *)
let drawn name view =
  let m, graph = shown name { view with hidden = [] } in
  let compiled graph = let p = Prog.compile graph in (graph, p, Joined.find p) in
  let whole = compiled graph in
  let _, _, bodies = whole in
  let kernel = List.filter (fun h -> not (Joined.plain bodies (gone m ~solo:view.solo [ h ]))) view.hidden in
  if kernel = [] then (m, { view with hidden = kernel }, whole)
  else begin
    (* the product's copies (Copy.built) are known by their nodes: those made again are known by the new ones too *)
    let again = Hashtbl.create 16 in
    let graph = without ~again m ~solo:view.solo kernel graph in
    let copies = m.built.copies @ Hashtbl.fold (fun made was l -> match List.assoc_opt was m.built.copies with Some c -> (made, c) :: l | None -> l) again [] in
    ({ m with built = { m.built with copies } }, { view with hidden = kernel }, compiled graph)
  end

(* The features with a node in the graph, and their parents, in the order of the code. *)
let features_of (m : Emit.t) =
  let seen = Hashtbl.create 64 and ids = Hashtbl.create 16 in
  let rec add f = if f <> 0 && not (Hashtbl.mem ids f) then (Hashtbl.replace ids f (); match List.find_opt (fun (x : Graph.feature) -> x.fid = f) m.built.features with Some x -> add x.parent | None -> ()) in
  let rec go (g : Graph.t) =
    if not (Hashtbl.mem seen g.id) then begin
      Hashtbl.replace seen g.id ();
      add g.feature;
      match g.node with Graph.Piece _ -> () | Apply a -> Array.iter go a.inputs | Select s -> go s.guard; go s.le; go s.gt | Copy c -> go c.shape
    end
  in
  go m.built.graph;
  List.sort (fun (a : Graph.feature) (b : Graph.feature) -> compare (a.file, a.line, a.fid) (b.file, b.line, b.fid)) (List.filter (fun (f : Graph.feature) -> Hashtbl.mem ids f.fid) m.built.features)

let colour = function Some (r, g, b) -> Json.Arr [ num r; num g; num b ] | None -> Json.Null

let coloured (m : Emit.t) = Emit.coloured m.built.features

(* A feature: where it is defined, whether it is a group, the frame it sits in if it has
   one (its origin and three axes, in the world), its colour if it has one, the bodies it
   is alone where it is made of the model's bodies (Joined.alone), and the faces it made
   with the numbers the shader gives them. *)
let feature ?(faces = []) ?paint ?alone (f : Graph.feature) =
  let frame =
    match f.frame with
    | None -> Json.Null
    | Some fr -> Json.Obj [ ("o", vec fr.t); ("x", vec (Frame.direction fr [| 1.; 0.; 0. |])); ("y", vec (Frame.direction fr [| 0.; 1.; 0. |])); ("z", vec (Frame.direction fr [| 0.; 0.; 1. |])) ]
  in
  Json.Obj
    [ ("id", int f.fid); ("name", Json.Str f.fname); ("path", Json.Str f.path); ("file", Json.Str f.file); ("line", int f.line); ("parent", int f.parent); ("group", Json.Bool f.group); ("frame", frame); ("colour", colour paint);
      ("hides", match f.hides with Some h -> num h | None -> Json.Null);
      ("alone", match alone with Some bodies -> Json.Arr (List.map (fun (b, ways) -> Json.Arr [ int b; Json.Arr (List.map (fun way -> Json.Arr (List.map int way)) ways) ]) bodies) | None -> Json.Null);
      ("faces", Json.Arr (List.map (fun (name, id) -> Json.Obj [ ("name", Json.Str name); ("id", int id) ]) faces)) ]

(* Each feature's own faces: the pieces it made, by the name within the feature. *)
let faces_of (m : Emit.t) (p : Prog.t) graph =
  let seen = Hashtbl.create 64 and faces = Hashtbl.create 16 in
  let rec go (g : Graph.t) =
    if not (Hashtbl.mem seen g.id) then begin
      Hashtbl.replace seen g.id ();
      match g.node with
      | Graph.Piece piece -> (
          match (Hashtbl.find_opt p.ids piece.name, List.find_opt (fun (f : Graph.feature) -> f.fid = g.feature) m.built.features) with
          | Some id, Some f ->
              let n = String.length f.path + 1 in
              let short = if String.starts_with ~prefix:(f.path ^ "/") piece.name then String.sub piece.name n (String.length piece.name - n) else piece.name in
              let known = Option.value ~default:[] (Hashtbl.find_opt faces f.fid) in
              if not (List.mem_assoc short known) then Hashtbl.replace faces f.fid (known @ [ (short, id) ])
          | _ -> ())
      | Apply a -> Array.iter go a.inputs
      | Select s -> go s.guard; go s.le; go s.gt
      | Copy c -> go c.shape
    end
  in
  go graph;
  fun (f : Graph.feature) -> Option.value ~default:[] (Hashtbl.find_opt faces f.fid)

(* A sketch: the feature it was drawn in, and each loop's spans as points in the world,
   on the plane it was drawn on. *)
let sketch (d : Sketch.drawn) =
  let world (x, y) = vec (Frame.apply d.frame (if d.turned then [| x; 0.; y |] else [| x; y; 0. |])) in
  let span (s : Sketch.span) = Json.Obj [ ("name", Json.Str s.name); ("points", Json.Arr (List.map world (Sketch.points s))) ] in
  Json.Obj [ ("feature", int d.feature); ("turned", Json.Bool d.turned); ("loops", Json.Arr (List.map (fun l -> Json.Arr (Array.to_list (Array.map span l))) d.loops)) ]

(* What a model shows from outside (Asset), for the page: its name, where it is as a
   feature's frame is given, its colour if it has one, and its triangles as a file the page asks the server for,
   named by a number made of its path. The file is made the first time, and again when
   the asset's own file or the kernel has changed: a large STEP file takes seconds. One
   that cannot be read is told with why, and the rest are shown. *)
let meshed : (string, (string * Json.t) list) Hashtbl.t = Hashtbl.create 16

let asset (a : Asset.placed) =
  let frame = [ ("o", vec a.frame.t); ("x", vec (Frame.direction a.frame [| 1.; 0.; 0. |])); ("y", vec (Frame.direction a.frame [| 0.; 1.; 0. |])); ("z", vec (Frame.direction a.frame [| 0.; 0.; 1. |])) ] in
  let id = Digest.to_hex (Digest.string a.path) in
  let made () =
    let st = try Unix.stat a.path with Unix.Unix_error _ -> failwith "there is no such file (an asset's path is from the design folder)" in
    let stamp = Printf.sprintf "%f %d %s" st.st_mtime st.st_size (Place.kernel ()) and kept = Place.asset id in
    if (try In_channel.with_open_bin (kept ^ ".of") In_channel.input_all <> stamp with Sys_error _ -> true) || not (Sys.file_exists kept) then begin
      let mesh = Asset.written (Asset.read a.path) in
      (* written whole, then put in place: two commands may be at it at once *)
      let tmp = Printf.sprintf "%s.%d" kept (Unix.getpid ()) in
      Out_channel.with_open_bin tmp (fun oc -> output_string oc mesh);
      Sys.rename tmp kept;
      Out_channel.with_open_bin (kept ^ ".of") (fun oc -> output_string oc stamp)
    end
  in
  (* a file shown many times, a part that is on a board a thousand times over, is looked at once *)
  let mesh =
    match Hashtbl.find_opt meshed a.path with
    | Some known -> known
    | None ->
        let found = try made (); [ ("mesh", Json.Str id) ] with Failure why | Sys_error why -> [ ("said", Json.Str (Printf.sprintf "%s: %s" a.path why)) ] in
        Hashtbl.replace meshed a.path found;
        found
  in
  Json.Obj ([ ("name", Json.Str a.name); ("feature", int a.feature); ("colour", colour a.colour) ] @ frame @ mesh)

(* ---- The bodies as triangles ----

   The page's other picture of a model (web/view.html, Mesh): each of its bodies
   (Joined) drawn from triangles, which a graphics card turns however large the model,
   where a ray marched through a large model's field is slow. A body is meshed alone
   (Surface), to a tolerance for looking at, and its triangles are kept in a file named
   by a number made of its graph: a body whose code did not change has the same number
   after a rebuild, and is not meshed again. *)

(* How far a triangle may be from the surface, for looking at: millimetres. Half of it
   takes a third longer; twice it is little quicker on a body with fine detail. *)
let viewing = 0.2

(* A graph as a number: the same for the same solid, whatever numbers its nodes were
   given and whichever features made them. Asked of several graphs, what they share is
   read once. Without [names] the faces' names are left out, and the number is of the
   field alone: the same for a part wherever it was built, under whatever features. *)
let numbered ?(names = true) () =
  let exprs = Hashtbl.create 1024 and nodes = Hashtbl.create 1024 in
  let kept memo id make = match Hashtbl.find_opt memo id with Some d -> d | None -> let d = Digest.string (make ()) in Hashtbl.replace memo id d; d in
  let rec expr (e : Expr.t) =
    kept exprs e.id (fun () ->
        match e.node with
        | Expr.X i -> Printf.sprintf "x%d" i
        | K v -> Printf.sprintf "k%h" v
        | Slot i -> Printf.sprintf "s%d" i
        | U (op, a) -> Printf.sprintf "u%d" (Hashtbl.hash op) ^ expr a
        | B (op, a, b) -> Printf.sprintf "b%d" (Hashtbl.hash op) ^ expr a ^ expr b)
  in
  let rec node (g : Graph.t) =
    kept nodes g.id (fun () ->
        Printf.sprintf "%h %h " g.lip g.jump
        ^
        match g.node with
        | Graph.Piece p -> "p" ^ expr p.field ^ if names then p.name else ""
        | Apply a -> "a" ^ (if not names then "" else match a.naming with Keep i -> Printf.sprintf "k%d" i | Made s -> "m" ^ s | Joined s -> "j" ^ s | Unnamed -> "u") ^ "\000" ^ expr a.formula ^ String.concat "" (Array.to_list (Array.map node a.inputs))
        | Select s -> Printf.sprintf "s%b %h " s.smooth s.step ^ node s.guard ^ node s.le ^ node s.gt
        | Copy c -> "c" ^ String.concat " " (List.map (Printf.sprintf "%h") (Array.to_list c.frame.t @ List.concat_map Array.to_list (Array.to_list c.frame.r))) ^ node c.shape)
  in
  node

(* What a body's triangles are good for besides its graph: the kernel's code that turns
   a graph into them, and the tolerance. Not the whole kernel (Place.kernel): a change
   to a sketch or a circuit board is no reason to mesh every body again, and where it
   changes a body, that body's graph is another. *)
let meshing =
  lazy
    (let code = List.map (fun f -> try Digest.file (Filename.concat (Place.home ()) ("lib/" ^ f ^ ".ml")) with Sys_error _ -> "") [ "expr"; "graph"; "prog"; "octree"; "extract"; "surface"; "asset" ] in
     String.concat "" code ^ Printf.sprintf "%h 1" viewing)

(* Each body's own graph, in the bodies' order: where the walk down from the model's
   root, through the unions that join them, comes to it. *)
let graphs (graph : Graph.t) (p : Prog.t) (found : Joined.found) =
  let of_body = Array.make (Array.length found.bodies) None and seen = Hashtbl.create 64 in
  let rec go (g : Graph.t) =
    if not (Hashtbl.mem seen g.id) then begin
      Hashtbl.replace seen g.id ();
      match (Hashtbl.find_opt p.index g.id, g.node) with
      | Some n, Graph.Select s when Joined.joins found n -> go s.le; go s.gt
      | Some n, _ when found.of_node.(n) >= 0 -> of_body.(found.of_node.(n)) <- Some g
      | _ -> ()
    end
  in
  go graph;
  of_body

(* A body cut into regions on its own, for the page's marched picture (below): the
   regions a body, and one more to every so many operations of a long one, up to the most.
   The same numbers as the product's own view of the synth has (assembly/view/view.py),
   which is where drawing an assembly body by body was seen to be fast. *)
let regions_a_body = 48
let regions_most = 384
let operations_a_region = 50

(* A body of fewer operations than this has one shader for all its regions, the whole
   of it: a region's own would be little shorter, and each is a shader more for the
   browser to compile. Nearly half the synth's bodies are that small. *)
let short = 100

(* What a body's regions are good for besides its graph: the code that cuts and writes
   them, and those numbers. *)
let cutting =
  lazy
    (let code = List.map (fun f -> try Digest.file (Filename.concat (Place.home ()) ("lib/" ^ f ^ ".ml")) with Sys_error _ -> "") [ "expr"; "graph"; "prog"; "octree"; "extract"; "shader"; "joined"; "region" ] in
     String.concat "" code ^ Printf.sprintf "%d %d %d %d 2" regions_a_body regions_most operations_a_region short)

(* A body that is a copy (Graph.Copy) is its shape in a frame, and what is kept of it is
   kept of the shape, in the shape's own coordinates: so the copies of one shape are
   meshed once and cut once between them, and the page draws what was made in each one's
   frame. [solid]: the graph that is meshed and cut, the shape of a copy or the body
   itself; [frame]: where a copy's is. *)
type kept = { solid : Graph.t; frame : Frame.t option; mesh : string; regions : string }

(* Each body of a view with the numbers its triangles and its regions are kept by. The
   regions are of the field alone and say nothing of faces, so theirs is the number
   without names: a part that is in two models, the assembly and the same taken apart,
   under other features in each, is cut once for both, and its shaders are the same
   text, which the page compiles once. *)
let meshes graph p bodies =
  let number = numbered () and nameless = numbered ~names:false () in
  let by number stamp g = Digest.to_hex (Digest.string (number g ^ Lazy.force stamp)) in
  Array.map
    (Option.map (fun (g : Graph.t) ->
         (* a copy of a copy is a copy: the shape of the innermost, in the frames together *)
         let rec whole (g : Graph.t) frame = match g.node with Graph.Copy c -> whole c.shape (Some (match frame with Some outer -> Frame.compose outer c.frame | None -> c.frame)) | _ -> (g, frame) in
         let solid, frame = whole g None in
         { solid; frame; mesh = by number meshing solid; regions = by nameless cutting solid }))
    (graphs graph p bodies)

(* The model's box as a frame's own coordinates have it: the box that holds its eight
   corners brought into the frame. A copy's shape is inside it, the copy being inside the
   model's. *)
let brought (frame : Frame.t option) lo hi =
  match frame with
  | None -> (lo, hi)
  | Some f ->
      let corners = List.init 8 (fun k -> Array.init 3 (fun a -> (if (k lsr a) land 1 = 0 then lo.(a) else hi.(a)) -. f.t.(a))) in
      let local = List.map (fun (c : float array) -> Array.init 3 (fun j -> (f.r.(0).(j) *. c.(0)) +. (f.r.(1).(j) *. c.(1)) +. (f.r.(2).(j) *. c.(2)))) corners in
      (Array.init 3 (fun a -> List.fold_left (fun m (c : float array) -> Float.min m c.(a)) infinity local), Array.init 3 (fun a -> List.fold_left (fun m (c : float array) -> Float.max m c.(a)) neg_infinity local))

(* A body's surface as triangles for the page (Asset.mesh), to within [viewing], in the
   model's box. A vertex is there once for each piece of surface it is seen in, with
   which way that piece faces at it: the field's own slope a little way into the
   triangle, so a curved face is lit as curved and a crease stays sharp. *)
let triangles ~lo ~hi (g : Graph.t) =
  let edges = Extract.extract ~fit:true ~depth:6 ~lo ~hi g in
  let s = Surface.mesh ~fit:true ~tol:viewing ~lo ~hi g edges in
  let p = Prog.compile g in
  let c = Prog.ctx p in
  let tree = Octree.build p c ~lo ~hi ~depth:5 in
  let index = Hashtbl.create (2 * Array.length s.points) and points = ref [] and normals = ref [] and count = ref 0 in
  let corners =
    Array.map
      (fun (a, b, c') ->
        let pa = s.points.(a) and pb = s.points.(b) and pc = s.points.(c') in
        let flat = Extract.cross (Extract.sub pb pa) (Extract.sub pc pa) in
        let corner v =
          let at = s.points.(v) in
          let x = Array.mapi (fun i q -> q +. (0.02 *. (pa.(i) +. pb.(i) +. pc.(i) -. (3. *. q)))) at in
          let r = Prog.eval p c (Octree.state tree x) x in
          match Hashtbl.find_opt index (v, r.part) with
          | Some k -> k
          | None ->
              (* the field's slope, or the triangle's own way where the field has none *)
              let n = if Extract.norm r.d.g > 0. && Extract.dot r.d.g flat >= 0. then r.d.g else flat in
              let long = Extract.norm n in
              points := at :: !points;
              normals := (if long > 0. then Extract.scale (1. /. long) n else [| 0.; 0.; 1. |]) :: !normals;
              Hashtbl.replace index (v, r.part) !count;
              incr count;
              !count - 1
        in
        let a = corner a in
        let b = corner b in
        [| a; b; corner c' |])
      s.triangles
  in
  let flat l = Array.concat (List.rev l) in
  { Asset.points = flat !points; normals = flat !normals; triangles = Array.concat (Array.to_list corners) }

(* A body cut into regions on its own, as the page takes it: its box, each shader's text
   with a number made of it and how many operations it is, each region as seven numbers (where its box starts
   and ends, which shader is its own), and the cells that are solid all through as six,
   for where a picture is cut. The cut is of the body's own box, drawn in onto it, so a
   small part of a large assembly has as many regions as a large one. No shader reads
   a switch: the page leaves a body out by not drawing its boxes. *)
let cut_alone ~lo ~hi (g : Graph.t) =
  let p = Prog.compile g in
  let c = Prog.ctx p in
  let lo, hi = Extract.fitted p c ~lo ~hi in
  let one = Region.lone p in
  let whole = Region.program ~switched:false p one (Prog.whole p) in
  let operations = Array.length whole.steps in
  let more = min regions_most (operations / operations_a_region) in
  let r = Region.cut ~switched:false ~most:(if more > regions_a_body * 3 / 2 then more else regions_a_body) p one c ~lo ~hi in
  let shaders = if operations < short then [| (whole, Region.written whole) |] else r.shaders in
  Json.to_string
    (Json.Obj
       [ ("operations", int operations); ("lo", vec lo); ("hi", vec hi);
         ("shaders", Json.Arr (Array.to_list (Array.map (fun ((made : Region.program), text) -> Json.Obj [ ("number", Json.Str (Digest.to_hex (Digest.string text))); ("text", Json.Str text); ("operations", int (Array.length made.steps)) ]) shaders)));
         ("regions", Json.Arr (List.concat_map (fun (g : Region.region) -> List.map num (Array.to_list g.lo @ Array.to_list g.hi) @ [ int (if operations < short then 0 else g.shader) ]) (Array.to_list r.regions)));
         ("solid", Json.Arr (List.concat_map (fun (lo, hi, _) -> List.map num (Array.to_list lo @ Array.to_list hi)) (Array.to_list r.solid))) ])

(* The bodies of a view meshed, or with [cut] cut into regions, those that are not yet, each written where the page asks
   for it (Place.body, Place.cut). The work is shared among as many processes as there are cores,
   the largest bodies first: a process each and not a core each of one process (Par),
   since the mesher makes much that is soon thrown away, and the cores of one process
   wait on each other to clear it. A body is marked while it is meshed, with the process
   that is at it, so no two are at one: these, or another command's, the page having
   asked again after a save. What cannot be meshed is noted with why, and not tried
   again; it is said, and the rest is there. A file no page has asked for in two weeks
   is removed. *)
let bodies ?(cut = false) name view =
  let m, _, (graph, p, found) = drawn name view in
  let place = if cut then Place.cut else Place.body in
  let old = Unix.gettimeofday () -. (14. *. 86400.) in
  let dir = Filename.dirname (Place.body "") in
  Array.iter (fun f -> let f = Filename.concat dir f in try if (Unix.stat f).st_mtime < old then Sys.remove f with Unix.Unix_error _ | Sys_error _ -> ()) (Sys.readdir dir);
  (* each number once: two bodies may be the same solid, and the copies of a shape are; a
     shape is made in the model's box as the first of its copies has it *)
  let by = Hashtbl.create 64 in
  Array.iter (Option.iter (fun (k : kept) -> let id = if cut then k.regions else k.mesh in if not (Hashtbl.mem by id) then Hashtbl.replace by id (k.solid, brought k.frame m.lo m.hi))) (meshes graph p found);
  let wanted = List.sort (fun (a, _, _) (b, _, _) -> compare b a) (Hashtbl.fold (fun id (g, box) l -> ((Prog.compile g).nodes, id, (g, box)) :: l) by []) in
  let failed id = place id ^ ".failed" in
  let settled id = Sys.file_exists (place id) || Sys.file_exists (failed id) in
  let written path text =
    let tmp = Printf.sprintf "%s.%d" path (Unix.getpid ()) in
    Out_channel.with_open_bin tmp (fun oc -> output_string oc text);
    Sys.rename tmp path
  in
  (* a body meshed, unless it is or another process is at it; with [wait], when that one is done *)
  let rec make ~wait ((_, id, (g, (lo, hi))) as body) =
    let mark = place id ^ ".making" in
    if not (settled id) then
      match Unix.openfile mark [ Unix.O_CREAT; Unix.O_EXCL; Unix.O_WRONLY ] 0o600 with
      | fd ->
          let pid = string_of_int (Unix.getpid ()) in
          ignore (Unix.write_substring fd pid 0 (String.length pid));
          Unix.close fd;
          Fun.protect
            ~finally:(fun () -> try Sys.remove mark with Sys_error _ -> ())
            (fun () ->
              match if cut then cut_alone ~lo ~hi g else Asset.written (triangles ~lo ~hi g) with
              | made -> written (place id) made
              | exception (Failure why | Invalid_argument why | Sys_error why) -> written (failed id) why
              | exception e -> written (failed id) (Printexc.to_string e))
      | exception Unix.Unix_error (Unix.EEXIST, _, _) ->
          if wait then begin
            (* until the process at it is done, or is no more *)
            let at_it () =
              match int_of_string_opt (String.trim (In_channel.with_open_bin mark In_channel.input_all)) with
              | Some pid -> ( try Unix.kill pid 0; true with Unix.Unix_error (Unix.ESRCH, _, _) -> false | Unix.Unix_error _ -> true)
              | None -> Unix.gettimeofday () -. (Unix.stat mark).st_mtime < 5.
              | exception (Sys_error _ | Unix.Unix_error _) -> false
            in
            while at_it () do Unix.sleepf 0.2 done;
            if not (settled id) then ((try Sys.remove mark with Sys_error _ -> ()); make ~wait body)
          end
  in
  let missing = List.filter (fun (_, id, _) -> not (settled id)) wanted in
  let workers =
    List.init (min Par.cores (List.length missing)) (fun _ ->
        match Unix.fork () with
        | 0 -> (try List.iter (make ~wait:false) missing with _ -> ()); Unix._exit 0
        | pid -> pid)
  in
  List.iter (fun pid -> ignore (Unix.waitpid [] pid)) workers;
  (* what another command had in hand as these went by *)
  List.iter (make ~wait:true) missing;
  let said = List.filter_map (fun (_, id, _) -> if Sys.file_exists (failed id) then Some (Json.Obj [ ("mesh", Json.Str id); ("said", Json.Str (try In_channel.with_open_bin (failed id) In_channel.input_all with Sys_error _ -> "")) ]) else None) wanted in
  Json.Obj [ ("bodies", int (List.length wanted)); ("failed", Json.Arr said) ]

(* ---- The model as the page draws it ---- *)

(* How the page draws the model: its box, its features and its sketches, and the model
   itself as a shader of its own, with where that shader's gates are entered (Shader): a
   file of 32-bit words, little-endian, which the page asks the server for. [hidden]:
   the features taken out of the model itself, of those the view hides ([drawn]); and
   its bodies, each with the features that take it out whole and those inside it, for
   the page to tell what else it switches off, and with the number its triangles are
   kept by and its part's colour, for the page's picture of triangles (below). *)
let scene name view =
  let m, view, (graph, p, bodies) = drawn name view in
  let meshes = meshes graph p bodies in
  let kept b which = match meshes.(b) with Some (k : kept) -> Json.Str (if which then k.regions else k.mesh) | None -> Json.Null in
  (* where a body that is a copy sits: what is kept of it is its shape's, to be drawn there *)
  let framed (fr : Frame.t) = Json.Obj [ ("o", vec fr.t); ("x", vec (Frame.direction fr [| 1.; 0.; 0. |])); ("y", vec (Frame.direction fr [| 0.; 1.; 0. |])); ("z", vec (Frame.direction fr [| 0.; 0.; 1. |])) ] in
  let sits b = match meshes.(b) with Some { frame = Some fr; _ } -> framed fr | _ -> Json.Null in
  (* which of the product's copies a body is, where it is one whole (Copy): by its label; and the product's copies,
     each with its body here, if it has one *)
  let copied = Array.map (fun g -> Option.bind g (fun (g : Graph.t) -> List.assoc_opt g.id m.built.copies)) (graphs graph p bodies) in
  let label b = match copied.(b) with Some (c : Copy.t) -> Json.Str c.label | None -> Json.Null in
  let copies =
    List.map
      (fun ((_, c) : int * Copy.t) ->
        let body = let found = ref Json.Null in Array.iteri (fun b k -> match k with Some (k : Copy.t) when k.label = c.label -> found := int b | _ -> ()) copied; !found in
        Json.Obj [ ("label", Json.Str c.label); ("part", Json.Str c.part); ("groups", Json.Arr (List.map (fun name -> Json.Str name) c.groups)); ("frame", framed c.frame); ("body", body) ])
      (List.fold_left (fun kept ((_, c) as one : int * Copy.t) -> if List.exists (fun ((_, k) : int * Copy.t) -> k.label = c.label) kept then kept else kept @ [ one ]) [] m.built.copies)
  in
  let painted b = match List.find_opt (fun (f : Graph.feature) -> f.fid = p.feature.(bodies.bodies.(b).node)) m.built.features with Some f -> colour (coloured m f) | None -> Json.Null in
  (* the part a body is of, by its name, as the clash check has it (Project.things): for the page's picture of what
     is into what, which leaves out the pairs the design says are meant (Clash.allow) *)
  let top, named = Project.part_of m in
  let part b = Json.Str (named (top p.feature.(bodies.bodies.(b).node))) in
  (* DEKAL_COPIES=0: every copy written out where it is, as before there were copies, to hold the one against the other *)
  let s = Shader.model ~shared:(Sys.getenv_opt "DEKAL_COPIES" <> Some "0") p bodies in
  let g = Shader.decisions p bodies (Prog.ctx p) s ~lo:m.lo ~hi:m.hi in
  Out_channel.with_open_bin (gates name view) (fun oc -> output_bytes oc g.table);
  let faces = faces_of m p graph in
  Json.Obj
    [ ("name", Json.Str name); ("solo", int view.solo); ("hidden", Json.Arr (List.map int view.hidden)); ("lo", vec m.lo); ("hi", vec m.hi); ("step", num (1. /. graph.lip)); ("nodes", int p.nodes); ("selects", int (Prog.selects p));
      ("root", Json.Str (Sys.getcwd ()));
      ("features", Json.Arr (List.map (fun (f : Graph.feature) -> feature ~faces:(faces f) ?paint:(coloured m f) ?alone:(Option.bind f.result (Joined.alone p bodies)) f) (features_of m)));
      ("sketches", Json.Arr (List.map sketch m.built.sketches));
      ("assets", Json.Arr (List.map asset m.built.assets));
      ("boards", int (List.length m.built.boards));
      ("bodies", Json.Arr (Array.to_list (Array.mapi (fun i (b : Joined.t) -> Json.Obj [ ("over", Json.Arr (List.map (fun way -> Json.Arr (List.map int way)) b.over)); ("inside", Json.Arr (List.map int b.inside)); ("mesh", kept i false); ("regions", kept i true); ("frame", sits i); ("colour", painted i); ("part", part i); ("label", label i) ]) bodies.bodies)));
      ("copies", Json.Arr copies);
      ("meant", Json.Arr (List.map (fun (a, b) -> Json.Arr [ Json.Str a; Json.Str b ]) m.built.meant));
      ("shader", Json.Str s.text);
      ("gates", Json.Obj [ ("lo", vec g.lo); ("cell", num g.cell); ("cells", Json.Arr (Array.to_list (Array.map int g.cells))); ("width", int Shader.width) ]) ]

(* The model cut into regions for the page's other way of drawing (Region), made when
   that is asked for: each shader's text with how many operations it is, and each
   region as seven numbers, where its box starts and ends and which shader is its own. *)
let regions name view most =
  let m, _, (_, p, bodies) = drawn name view in
  let r = Region.cut ~most p bodies (Prog.ctx p) ~lo:m.lo ~hi:m.hi in
  Json.Obj
    [ ("operations", int r.total);
      ("shaders", Json.Arr (Array.to_list (Array.map (fun ((made : Region.program), text) -> Json.Obj [ ("text", Json.Str text); ("operations", int (Array.length made.steps)) ]) r.shaders)));
      ("regions", Json.Arr (List.concat_map (fun (g : Region.region) -> List.map num (Array.to_list g.lo @ Array.to_list g.hi) @ [ int g.shader ]) (Array.to_list r.regions)));
      (* the cells inside the solid, seven numbers each, the last the body it is inside: where a cut shows the solid cut open *)
      ("solid", Json.Arr (List.concat_map (fun (lo, hi, body) -> List.map num (Array.to_list lo @ Array.to_list hi) @ [ int body ]) (Array.to_list r.solid))) ]

(* What the ray from o along d hits: sphere tracing inside the model's box, as the
   shader does, then the full evaluation at the point reached. *)
let pick ?cut name view o d =
  let m, graph = shown name view in
  let p = Prog.compile graph in
  let c = Prog.ctx p and whole = Prog.whole p in
  let tn = ref 0. and tf = ref infinity in
  for a = 0 to 2 do
    let t0 = (m.lo.(a) -. o.(a)) /. d.(a) and t1 = (m.hi.(a) -. o.(a)) /. d.(a) in
    tn := Float.max !tn (Float.min t0 t1);
    tf := Float.min !tf (Float.max t0 t1)
  done;
  let diag = sqrt (Array.fold_left ( +. ) 0. (Array.map2 (fun l h -> (h -. l) *. (h -. l)) m.lo m.hi)) in
  let at t = Array.mapi (fun a v -> v +. (t *. d.(a))) o in
  let value t = Prog.value p c whole (at t) in
  (* with the picture cut (Render.kept), only where the model is kept *)
  let from, until, through = match cut with Some plane -> Render.kept plane o d (!tn, !tf) | None -> (!tn, !tf, false) in
  (* as the pictures are marched (Render.marched): to a surface, past a skin; or the
     cut itself, where the ray comes through it into the solid *)
  let found () =
    if through && value from < 0. then Some (from, true)
    else Option.map (fun t -> (t, false)) (Render.marched ~most:4000 ~eps:(1e-6 *. diag) ~step:(1. /. graph.lip) ~from ~until value)
  in
  match if from >= until then None else found () with
  | None -> Json.Obj [ ("hit", Json.Bool false) ]
  | Some (t, on_cut) ->
      let x = at t in
      let s = Prog.eval p c whole x in
      let made = match List.find_opt (fun (f : Graph.feature) -> f.fid = s.feature) m.built.features with Some f -> feature f | None -> Json.Null in
      (* which way the surface faces there: out of the solid, or on the cut, out of what is kept *)
      let normal = match cut with Some (n, _) when on_cut -> n | _ -> s.d.g in
      let long = sqrt ((normal.(0) *. normal.(0)) +. (normal.(1) *. normal.(1)) +. (normal.(2) *. normal.(2))) in
      Json.Obj
        [ ("hit", Json.Bool true); ("at", vec x); ("normal", vec (Array.map (fun v -> if long > 0. then v /. long else 0.) normal));
          ("face", Json.Str (if on_cut then "the cut" else Prog.face_name p s.face)); ("face_id", int (if on_cut then -1 else s.face)); ("cut", Json.Bool on_cut); ("feature", made); ("value", num s.d.v) ]
