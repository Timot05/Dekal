(* A board written out for whoever makes it: a Gerber file a layer and the files of its
   holes.

   Every layer that is a picture, copper, the solder mask's openings, the paste, is its
   field's edge as loops of lines and arcs (Circuit_loops), and is written as filled
   regions of exactly those. Nothing is drawn piece by piece: a pad, a trace and a pour
   are all one thing by then, the copper of that side. Where copper has a hole in it,
   and copper again in that hole (a pad in the clearing a pour leaves it), the loops
   are painted by how deep they lie: dark, then clear over it, then dark again.

   The file of a layer says lengths in millimetres, in whole millionths of one, and
   what it is a layer of, for the maker's program to sort by. The board's outline and
   the openings in it are a thin line drawn along them. Holes are two files, those with
   copper through them and those without, each hole by its drill.

   [read] takes a layer's file back into loops, so that what was written can be held
   against the field it was written from. It reads what [layer] writes and no more. *)
open Circuit_copper
module L = Circuit_loops

(* A length as the files have it: whole millionths of a millimetre. *)
let whole x = let v = Float.round (x *. 1e6) in if v = 0. then 0. else v
let said x = Printf.sprintf "%.0f" (whole x)

let head ~about ~what ~polarity =
  String.concat "\n"
    [ "%TF.GenerationSoftware,mk52,mk52,1*%"; Printf.sprintf "%%TF.FileFunction,%s*%%" what; Printf.sprintf "%%TF.FilePolarity,%s*%%" polarity; "%FSLAX46Y46*%"; "%MOMM*%"; Printf.sprintf "G04 %s*" about; "G75*"; "" ]

(* Curves gone along from where the pen is: a line, or an arc by where it ends and where
   its centre is from where it starts. [last]: where the run is to end, to the digit,
   when it is to close on where it began. *)
let along b ~from ?last curves =
  let at = ref from and mode = ref "" in
  let set m = if !mode <> m then (mode := m; Buffer.add_string b (m ^ "*\n")) in
  let n = List.length curves in
  List.iteri
    (fun i c ->
      let x, y = match last with Some p when i = n - 1 -> p | _ -> let x, y = L.at c 1. in (whole x, whole y) in
      (match c with
       | L.Straight _ ->
           set "G01";
           Buffer.add_string b (Printf.sprintf "X%.0fY%.0fD01*\n" x y)
       | L.Round ((ox, oy), _, _, sweep) ->
           set (if sweep > 0. then "G03" else "G02");
           Buffer.add_string b (Printf.sprintf "X%.0fY%.0fI%.0fJ%.0fD01*\n" x y (whole ox -. fst !at) (whole oy -. snd !at)));
      at := (x, y))
    curves

let start c = let x, y = L.at c 0. in (whole x, whole y)

(* A layer that is a picture: its loops, painted by how deep each lies. *)
let layer ~about ~what ?(polarity = "Positive") loops =
  let b = Buffer.create 65536 in
  Buffer.add_string b (head ~about ~what ~polarity);
  let deep = List.combine (L.depths loops) loops in
  let most = List.fold_left (fun m (d, _) -> max m d) 0 deep in
  for d = 0 to most do
    match List.filter_map (fun (at, loop) -> if at = d && loop <> [] then Some loop else None) deep with
    | [] -> ()
    | these ->
        Buffer.add_string b (if d land 1 = 0 then "%LPD*%\n" else "%LPC*%\n");
        Buffer.add_string b "G36*\n";
        List.iter
          (fun loop ->
            let x, y = start (List.hd loop) in
            Buffer.add_string b (Printf.sprintf "X%.0fY%.0fD02*\n" x y);
            along b ~from:(x, y) ~last:(x, y) loop)
          these;
        Buffer.add_string b "G37*\n"
  done;
  Buffer.add_string b "M02*\n";
  Buffer.contents b

(* The board's outline and the openings in it, as a line a tenth of a millimetre wide
   along each. *)
let profile ~about (b : Circuit_board.t) =
  let out = Buffer.create 4096 in
  Buffer.add_string out (head ~about ~what:"Profile,NP" ~polarity:"Positive");
  Buffer.add_string out "%ADD10C,0.100000*%\nD10*\n";
  List.iter
    (fun (sketch : Sketch.t) ->
      match List.map L.of_span (Array.to_list sketch) with
      | [] -> ()
      | first :: _ as curves ->
          let x, y = start first in
          Buffer.add_string out (Printf.sprintf "X%.0fY%.0fD02*\n" x y);
          along out ~from:(x, y) ~last:(x, y) curves)
    (b.outline :: b.cut);
  Buffer.add_string out "M02*\n";
  Buffer.contents out

(* ---- Holes ---- *)

(* The board's holes: those with copper through them, a via's and a pin's, and those
   without, which are the ones the board was given bare. Each once. *)
let holes (b : Circuit_board.t) =
  let bare = List.filter_map (fun (p : piece) -> if p.bare then match p.shape with Line (c, _, r) -> Some (c, 2. *. r) | _ -> None else None) (Circuit_board.pieces b) in
  let once = Hashtbl.create 1024 in
  let all = List.filter (fun ((x, y), d) -> let k = (whole x, whole y, whole d) in if Hashtbl.mem once k then false else (Hashtbl.replace once k (); true)) (Circuit_board.holes b) in
  List.partition (fun (at, d) -> not (List.exists (fun (c, w) -> far c at < 1e-6 && Float.abs (w -. d) < 1e-6) bare)) all

(* A file of holes, by drill: the smallest first. *)
let drilled ~plated ~layers holes =
  let b = Buffer.create 4096 in
  let sizes = List.sort_uniq compare (List.map (fun (_, d) -> whole d) holes) in
  Buffer.add_string b "M48\n; holes written by mk52, lengths in millimetres\n; FORMAT={-:-/ absolute / metric / decimal}\n; #@! TF.GenerationSoftware,mk52,mk52,1\n";
  Buffer.add_string b (Printf.sprintf "; #@! TF.FileFunction,%s,1,%d,%s\nFMAT,2\nMETRIC\n" (if plated then "Plated" else "NonPlated") layers (if plated then "PTH" else "NPTH"));
  List.iteri (fun i d -> Buffer.add_string b (Printf.sprintf "T%dC%.3f\n" (i + 1) (d /. 1e6))) sizes;
  Buffer.add_string b "%\nG90\nG05\n";
  List.iteri
    (fun i d ->
      Buffer.add_string b (Printf.sprintf "T%d\n" (i + 1));
      List.iter (fun ((x, y), w) -> if whole w = d then Buffer.add_string b (Printf.sprintf "X%.4fY%.4f\n" x y)) holes)
    sizes;
  Buffer.add_string b "T0\nM30\n";
  Buffer.contents b

(* ---- A board's files ---- *)

type written = {
  name : string;  (** the file's name *)
  text : string;
  holds : string;  (** what it is, in a few words *)
  loops : L.curve list list;  (** a picture's loops, none for the others *)
  inside : ((float * float) -> bool) option;  (** the field a picture was written from *)
  loose : int;  (** runs of its edge that did not close: none, when all is well *)
}

(* The solder mask is open round every pad by the board's own measure ([mask]: another),
   and wherever the board draws it open besides; vias are covered by it. The paste is on
   every pad that has no hole, and wherever the board draws more. A side's silkscreen is
   a file where the side has any. *)
let files ?mask (b : Circuit_board.t) =
  let mask = Option.value ~default:b.mask mask in
  let n = List.length b.layers in
  let stem = String.map (function ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-') as c -> c | _ -> '_') b.name in
  let picture ending what ?polarity holds inside (found : L.found) =
    { name = stem ^ ending; text = layer ~about:(b.name ^ ", " ^ holds) ~what ?polarity found.loops; holds; loops = found.loops; inside = Some inside; loose = found.loose }
  in
  let copper =
    List.mapi
      (fun i side ->
        let ending, where = if i = 0 then (".GTL", "Top") else if i = n - 1 then (".GBL", "Bot") else (Printf.sprintf ".G%d" i, "Inr") in
        let _, _, inside, found, _ = L.copper b side in
        picture ending (Printf.sprintf "Copper,L%d,%s" (i + 1) where) (Printf.sprintf "the copper of the %s" (Circuit_copper.said side)) inside found)
      b.layers
  in
  let pads = Circuit_board.pads b in
  let outer = match b.layers with [] -> [] | [ only ] -> [ (only, "T", "Top") ] | first :: rest -> [ (first, "T", "Top"); (List.nth rest (List.length rest - 1), "B", "Bot") ] in
  let masks =
    List.concat_map
      (fun (side, letter, where) ->
        let on_side = List.filter (fun (p : piece) -> List.mem side p.on) pads in
        let drawn sheet = Circuit_board.drawings b sheet side in
        let open_, found = L.union ~grown:mask ~also:(drawn Mask) on_side and pasted, paste = L.union ~also:(drawn Paste) (List.filter (fun (p : piece) -> p.on = [ side ] && not p.bare) on_side) in
        [ picture (Printf.sprintf ".G%sS" letter) ("Soldermask," ^ where) ~polarity:"Negative" (Printf.sprintf "where the solder mask is open on the %s" (Circuit_copper.said side)) open_ found;
          picture (Printf.sprintf ".G%sP" letter) ("Paste," ^ where) (Printf.sprintf "the paste on the %s" (Circuit_copper.said side)) pasted paste ]
        @ (match drawn Silk with
           | [] -> []
           | ink -> let inked, silk = L.union ink in [ picture (Printf.sprintf ".G%sO" letter) ("Legend," ^ where) (Printf.sprintf "the silkscreen on the %s" (Circuit_copper.said side)) inked silk ]))
      outer
  in
  let plated, bare = holes b in
  let plain name text holds = { name = stem ^ name; text; holds; loops = []; inside = None; loose = 0 } in
  copper @ masks
  @ [ plain ".GKO" (profile ~about:(b.name ^ ", its outline") b) (Printf.sprintf "the board's outline and %d openings in it" (List.length b.cut));
      plain "-PTH.drl" (drilled ~plated:true ~layers:n plated) (Printf.sprintf "%d holes with copper through them" (List.length plated));
      plain "-NPTH.drl" (drilled ~plated:false ~layers:n bare) (Printf.sprintf "%d holes without" (List.length bare)) ]

(* ---- A layer's file read back ---- *)

(* What a layer's file paints, in the order it paints it: dark or clear, and the loops. *)
let read text =
  let painted = ref [] and dark = ref true and mode = ref 1 and at = ref (0., 0.) in
  let loops = ref [] and loop = ref [] in
  let close () = if !loop <> [] then (loops := List.rev !loop :: !loops; loop := []) in
  let number s from =
    let j = ref from in
    while !j < String.length s && (match s.[!j] with '0' .. '9' | '-' | '+' -> true | _ -> false) do incr j done;
    (float_of_string (String.sub s from (!j - from)) /. 1e6, !j)
  in
  List.iter
    (fun raw ->
      let w = String.trim (String.concat "" (String.split_on_char '%' raw)) in
      if w = "LPD" then dark := true
      else if w = "LPC" then dark := false
      else if w = "G36" then (loops := []; loop := [])
      else if w = "G37" then (close (); painted := (!dark, List.rev !loops) :: !painted)
      else if w = "G01" then mode := 1
      else if w = "G02" then mode := 2
      else if w = "G03" then mode := 3
      else if String.length w > 0 && w.[0] = 'X' then begin
        let x, i = number w 1 in
        let y, i = number w (i + 1) in
        let (di, dj), i = if i < String.length w && w.[i] = 'I' then (let a, i = number w (i + 1) in let c, i = number w (i + 1) in ((a, c), i)) else ((0., 0.), i) in
        let op = String.sub w i (String.length w - i) in
        if op = "D02" then (close (); at := (x, y))
        else if op = "D01" then begin
          (if !mode = 1 then loop := L.Straight (!at, (x, y)) :: !loop
           else
             let ox = fst !at +. di and oy = snd !at +. dj in
             let from = Float.atan2 (snd !at -. oy) (fst !at -. ox) and upto = Float.atan2 (y -. oy) (x -. ox) in
             let sweep = if !mode = 3 then (let t = upto -. from in if t <= 1e-9 then t +. turn else t) else let t = from -. upto in -.(if t <= 1e-9 then t +. turn else t) in
             loop := L.Round ((ox, oy), far !at (ox, oy), from, sweep) :: !loop);
          at := (x, y)
        end
      end)
    (String.split_on_char '*' text);
  List.rev !painted

(* Whether a place is dark in what a file paints. *)
let dark_in painted =
  let layers = List.map (fun (dark, loops) -> (dark, L.within loops)) painted in
  fun p -> List.fold_left (fun now (dark, has) -> if has p then dark else now) false layers
