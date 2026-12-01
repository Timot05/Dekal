(* muthurcad board <model> ...: the circuit board a model builds (lib/circuit.ml), checked,
   drawn, or written as a page that draws it with the graphics card.

   A board goes with the model whose code built it (Circuit.Board.make): a model
   of a board alone, or an assembly with its boards in it. Where a model has several,
   the board is named after the model. *)
open Muthurcad
module C = Circuit

let usage = "muthurcad board <model> [a board's name] [check [all] [fields] | loops [front|back|inner1] [check] | gerber | picture [front|back|inner1|all] [width=2400] [window=x0,y0,x1,y1] | view]"

let rec run name words =
  match words with
  (* for the model's own page: every board of it, as data *)
  | [ "scene" ] ->
      (* a model that is open in the page is read as the page has it, and not built again *)
      let boards =
        C.Copper.timed "the model, read or built" (fun () ->
            match Emit.read ~kernel:(Place.kernel ()) (Place.model name) with m -> m.built.boards | exception (Sys_error _ | Failure _) -> (Project.model name).built.boards)
      in
      let data = List.map (C.Page.data ~grids:false) boards in
      print_endline (C.Copper.timed "written as text" (fun () -> Json.to_string (Json.Arr data)))
  | _ -> one name words

and one name words =
  let m = Project.model name in
  let boards = m.built.boards in
  if boards = [] then failwith (Printf.sprintf "%s builds no circuit board: one goes with a model whose code builds it (Circuit.Board.make)" m.name);
  let b, words =
    match words with
    | w :: rest when List.exists (fun (b : C.Board.t) -> b.name = w) boards -> (List.find (fun (b : C.Board.t) -> b.name = w) boards, rest)
    | _ when List.length boards > 1 -> failwith (Printf.sprintf "%s has %d boards: say which after it, one of %s" m.name (List.length boards) (String.concat ", " (List.map (fun (b : C.Board.t) -> b.name) boards)))
    | _ -> (List.hd boards, words)
  in
  let file = m.name ^ if List.length boards > 1 then "." ^ b.name else "" in
  let full out = if Filename.is_relative out then Filename.concat (Sys.getcwd ()) out else out in
  match words with
  | [] -> print_endline (C.Check.report b)
  | "check" :: words when List.for_all (fun w -> w = "all" || w = "fields") words -> print_endline (C.Check.report ~all:(List.mem "all" words) ~fields:(List.mem "fields" words) b)
  | "picture" :: rest ->
      let width = List.find_map (fun w -> Scanf.sscanf_opt w "width=%d" Fun.id) rest and window = List.find_map (fun w -> Scanf.sscanf_opt w "window=%f,%f,%f,%f" (fun a b c d -> (a, b, c, d))) rest in
      let view, said =
        match List.filter (fun w -> not (String.contains w '=')) rest with
        | [] | [ "all" ] -> (C.Draw.Both_sides, "all")
        | [ "front" ] -> (C.Draw.Side C.Copper.Front, "front")
        | [ "back" ] -> (C.Draw.Side C.Copper.Back, "back")
        | [ w ] when Scanf.sscanf_opt w "inner%d" Fun.id <> None -> (C.Draw.Side (C.Copper.Inner (Scanf.sscanf w "inner%d" Fun.id)), w)
        | _ -> failwith usage
      in
      let png, colours = C.Draw.picture ?width ?window b view in
      let out = Place.picture (Printf.sprintf "%s.board.%s" file said) in
      Out_channel.with_open_bin out (fun oc -> output_string oc png);
      if List.length colours <= 24 then List.iter (fun (net, (r, g, bl)) -> Printf.printf "%s is #%02x%02x%02x\n" net r g bl) colours
      else Printf.printf "%d nets, in %d colours taken in turn\n" (List.length colours) (Array.length C.Draw.palette);
      print_endline (full out)
  | "loops" :: rest ->
      (* a side's copper as closed loops of lines and arcs, found from its field (lib/circuit_loops.ml) *)
      let checked = List.mem "check" rest in
      let side, said =
        match List.filter (( <> ) "check") rest with
        | [] | [ "front" ] -> (C.Copper.Front, "front")
        | [ "back" ] -> (C.Copper.Back, "back")
        | [ w ] when Scanf.sscanf_opt w "inner%d" Fun.id <> None -> (C.Copper.Inner (Scanf.sscanf w "inner%d" Fun.id), w)
        | _ -> failwith usage
      in
      let began = Unix.gettimeofday () in
      let pieces, curves, inside, (found : C.Loops.found), pours = C.Loops.copper b side in
      let round, about = List.partition (fun l -> C.Loops.area l > 0.) found.loops in
      let spans = List.concat found.loops in
      let arcs = List.length (List.filter (function C.Loops.Round _ -> true | C.Loops.Straight _ -> false) spans) in
      let out = Place.under "boards" (Printf.sprintf "%s.%s.svg" file said) in
      Out_channel.with_open_bin out (fun oc -> output_string oc (C.Loops.svg found.loops));
      Printf.printf "%s, the %s: %d pieces of copper, whose outlines are %d curves, cut into %d stretches the field was asked about.\n" b.name (C.Copper.said side) pieces curves found.asked;
      Printf.printf "Its edge is %d loops: %d round copper and %d round holes in it, of %d lines and %d arcs. %.4f mm2 of copper.\n" (List.length found.loops) (List.length round) (List.length about) (List.length spans - arcs) arcs
        (List.fold_left (fun sum l -> sum +. C.Loops.area l) 0. found.loops);
      List.iter
        (fun (p : C.Loops.poured) ->
          let kept, all = p.islands in
          Printf.printf "%s is poured over it: %d island%s on the net%s, its edge %d loops.%s\n" p.net kept (if kept = 1 then "" else "s")
            (if all > kept then Printf.sprintf ", %d that reached none of it left out" (all - kept) else "") (List.length p.edge) (if p.loose > 0 then Printf.sprintf " NOT CLOSED: %d runs." p.loose else "");
          List.iteri (fun i ((ax, ay), (bx, by)) -> if i < 6 then Printf.printf "  from (%.6f, %.6f) it broke off at (%.6f, %.6f)\n" ax ay bx by) p.loose_at)
        pours;
      if found.loose > 0 then begin
        Printf.printf "NOT CLOSED: %d runs of edge joined into no loop; the first of them:\n" found.loose;
        List.iteri (fun i ((ax, ay), (bx, by)) -> if i < 6 then Printf.printf "  from (%.6f, %.6f) it broke off at (%.6f, %.6f)\n" ax ay bx by) found.loose_at
      end;
      Printf.printf "Found in %.2f s.\n" (Unix.gettimeofday () -. began);
      if checked then begin
        let asked, unlike = C.Loops.held_against ~inside found.loops in
        Printf.printf "Held against the field at %d places thrown at random, half of them within 0.3 of the edge: %s.\n" asked
          (if unlike = 0 then "the loops and the field say the same of every one" else Printf.sprintf "THEY DIFFER at %d" unlike)
      end;
      print_endline (full out)
  | [ "gerber" ] ->
      (* the board's files for whoever makes it (lib/circuit_gerber.ml), each picture read back and held against the design, place by place *)
      let began = Unix.gettimeofday () in
      let dir = Place.under "boards" (file ^ ".gerber") in
      if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
      let files = C.Copper.timed "the files made" (fun () -> C.Gerber.files b) in
      Printf.printf "%s, for its maker: %d files in %s\n" b.name (List.length files) (full dir);
      List.iter
        (fun (f : C.Gerber.written) ->
          Out_channel.with_open_bin (Filename.concat dir f.name) (fun oc -> output_string oc f.text);
          let checked =
            match f.inside with
            | None -> ""
            | Some inside ->
                let painted = C.Gerber.read f.text in
                let back = List.concat_map snd painted in
                let asked, unlike = C.Loops.held_against ~inside ~says:(C.Gerber.dark_in painted) ~places:50_000 back in
                Printf.sprintf ": %d outlines%s; read back, it %s" (List.length f.loops) (if f.loose > 0 then Printf.sprintf ", %d RUNS NOT CLOSED" f.loose else "")
                  (if List.length back <> List.length f.loops then Printf.sprintf "HAS %d OUTLINES" (List.length back) else if unlike = 0 then Printf.sprintf "says what the design says at %d places" asked else Printf.sprintf "DIFFERS FROM THE DESIGN at %d of %d places" unlike asked)
          in
          Printf.printf "  %-28s %s%s\n" f.name f.holds checked)
        files;
      (* one file to send, where the system has the means to pack it *)
      let packed = dir ^ ".zip" in
      (try Sys.remove packed with Sys_error _ -> ());
      if Sys.command (Printf.sprintf "cd %s && zip -q -j %s %s >/dev/null 2>&1" (Filename.quote dir) (Filename.quote (full packed)) (String.concat " " (List.map (fun (f : C.Gerber.written) -> Filename.quote f.name) files))) = 0
      then Printf.printf "Packed: %s\n" (full packed);
      if List.exists (fun (f : C.Board.fill) -> not f.islands) b.pours then print_endline "A piece of a fill that reaches no copper of its net is in these files like the rest: to leave one out, keep an area free there.";
      Printf.printf "Written in %.2f s. Not in these files: anything the board's code does not say.\n" (Unix.gettimeofday () -. began)
  | [ "view" ] ->
      let out = Place.under "boards" (file ^ ".html") in
      Out_channel.with_open_bin out (fun oc -> output_string oc (C.Page.write ~template:(Filename.concat (Place.home ()) "web/board.html") b));
      print_endline (full out)
  | _ -> failwith usage

(* muthurcad footprint <file.kicad_mod> ...: each footprint file as OCaml, printed, to be kept
   in a project as code. A file that cannot be read is said in a comment, and the rest
   are written all the same. *)
let footprints files =
  if files = [] then failwith "muthurcad footprint <file.kicad_mod> ...";
  print_string
    "(* Footprints, each made from its maker's file once (muthurcad footprint <file> ...) and code\n   since: pads by number, shape, place and size, y up, and the room the part takes. *)\nopen Muthurcad.Circuit.Footprint\n";
  List.iter
    (fun path ->
      match C.Footprint.read path with
      | f -> Printf.printf "\n(* %s *)\n%s" (Filename.basename path) (C.Footprint.code f)
      | exception Failure why -> Printf.printf "\n(* %s: not made. %s *)\n" (Filename.basename path) why)
    files
