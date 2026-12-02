(* A model handed from one program to another, as a file.

   Each feature of a part is a file of its own (<part>/<feature>.ml, in a design folder) with
   [let graph () = ...]. It is compiled into a small program of its own, which builds the
   graph and writes it out ([main]): the graph, the features made on the way, the
   sketches drawn and the assets shown. The command (cli/main.ml) runs that program, adds where the model is to
   be looked at, and writes the whole where the page finds it ([write]); what the page asks
   of the model is answered from that file ([read], cli/scene.ml).

   The form is OCaml's own (Marshal), which is only safe between programs built from the
   same kernel. So a file starts with the kernel's stamp, and a reader with another
   stamp refuses it. *)
type built = {
  graph : Graph.t;
  features : Graph.feature list;
  sketches : Sketch.drawn list;
  assets : Asset.placed list;
  meant : (string * string) list;  (** pairs of parts said to be meant to touch (Clash.allow) *)
  boards : Circuit_board.t list;  (** the circuit boards made solid in it (Circuit_board.solid) *)
  copies : (int * Copy.t) list;  (** the copies it was built from (Copy.built), each with the node of the graph it is, in the order they were built *)
}

(* What has been built in this program so far, around its graph. *)
(* A feature's colour: its own, or that of the nearest feature around it that has one. *)
let rec coloured (features : Graph.feature list) (f : Graph.feature) =
  match f.colour with Some c -> Some c | None -> Option.bind (List.find_opt (fun (x : Graph.feature) -> x.fid = f.parent) features) (coloured features)

(* What was drawn or shown inside a shape that is copied (Graph.copies) was drawn once,
   in the shape's own coordinates: it is there for each frame the shape sits in. *)
let built graph =
  let sketches = List.concat_map (fun (d : Sketch.drawn) -> List.map (fun at -> { d with frame = Frame.compose at d.frame }) (Graph.sits d.scope)) (List.rev !Sketch.drawn) in
  let assets = List.concat_map (fun (a : Asset.placed) -> List.map (fun at -> { a with frame = Frame.compose at a.frame }) (Graph.sits a.scope)) (List.rev !Asset.shown) in
  let boards = List.concat_map (fun (b : Circuit_board.t) -> List.map (fun at -> { b with frame = Frame.compose at b.frame }) (Graph.sits b.scope)) (List.rev !Circuit_board.made) in
  { graph; features = !Graph.features; sketches; assets; meant = List.rev !Clash.meant; boards; copies = List.rev !Copy.said }

type t = { name : string; lo : float array; hi : float array; built : built }

(* What a feature's program does: build, and write what was built to its output. *)
let main build =
  let graph = build () in
  set_binary_mode_out stdout true;
  Marshal.to_channel stdout (built graph) []

(* A model read is from another program, which numbered its nodes and its formulas as
   it made them; this one numbers its own from nothing. What it makes from here on is
   numbered above everything in the model: whatever knows a node or a formula by its
   number then never takes one of this program's for one of the model's. *)
let above (b : built) =
  let nodes = Hashtbl.create 1024 and formulas = Hashtbl.create 4096 in
  let rec formula (e : Expr.t) =
    if not (Hashtbl.mem formulas e.id) then begin
      Hashtbl.replace formulas e.id ();
      Expr.counter := max !Expr.counter e.id;
      match e.node with Expr.U (_, a) -> formula a | B (_, a, c) -> formula a; formula c | X _ | K _ | Slot _ -> ()
    end
  in
  let rec node (g : Graph.t) =
    if not (Hashtbl.mem nodes g.id) then begin
      Hashtbl.replace nodes g.id ();
      Graph.counter := max !Graph.counter g.id;
      match g.node with
      | Graph.Piece p -> formula p.field
      | Apply a -> formula a.formula; Array.iter node a.inputs
      | Select s -> node s.guard; node s.le; node s.gt
      | Copy c -> node c.shape
    end
  in
  node b.graph;
  List.iter (fun (f : Graph.feature) -> Option.iter node f.result; List.iter node f.each) b.features;
  b

let built_of ic : built = above (Marshal.from_channel ic)

let write ~kernel path (m : t) =
  let tmp = path ^ ".tmp" in
  Out_channel.with_open_bin tmp (fun oc -> output_string oc (kernel ^ "\n"); Marshal.to_channel oc m []);
  Sys.rename tmp path

let read ~kernel path : t =
  In_channel.with_open_bin path (fun ic ->
      if input_line ic <> kernel then failwith "this model was written by another build of the kernel";
      let m : t = Marshal.from_channel ic in
      ignore (above m.built);
      m)
