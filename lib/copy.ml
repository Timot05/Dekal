(* The copies of a product: each thing in it, by a name of its own.

   A product is a list of copies: of which part each is, what this one is called, where
   it is assembled, and the groups the page lists it under. The model is built from the
   list ([built], [grouped]): each part once, in coordinates of its own, and put in each
   of its copies' frames (Graph.copies). Which copy each of those is, is kept ([said])
   and written out with the model (Emit.built): so the page's bodies and the clash check
   say a copy by its label, and whatever reads the model has the product as it is
   designed, copy by copy.

   A view of a product is the same list with copies left out or moved ([view]): it cannot
   add a part, nor change what a copy is. A list written out by hand is held to the
   product ([held]). *)

type t = {
  part : string;  (** which of the product's parts it is, by the part's name among the shapes *)
  label : string;  (** this copy's own name, no other copy's *)
  frame : Frame.t;  (** where it is, in the frame it is built in *)
  groups : string list;  (** the groups the page lists it under, the outermost first *)
}

let make ?(groups = []) part label frame = { part; label; frame; groups }

(* A copy in each of [frames], called "<label> 0", "<label> 1", and so on. *)
let each ?groups part label frames = List.mapi (fun i frame -> make ?groups part (Printf.sprintf "%s %d" label i) frame) frames

let starts prefix label = String.length label >= String.length prefix && String.sub label 0 (String.length prefix) = prefix

(* A view of [copies]. [only]: those kept, whose labels start with one of these;
   [without]: those left out, likewise; [move]: where a copy is in the view, the copy
   given as it is in the list. *)
let view ?only ?(without = []) ?(move = fun c -> c.frame) copies =
  let kept c = (match only with Some these -> List.exists (fun prefix -> starts prefix c.label) these | None -> true) && not (List.exists (fun prefix -> starts prefix c.label) without) in
  List.filter_map (fun c -> if kept c then Some { c with frame = move c } else None) copies

(* [copies], which were written out one by one, are the product [of_]: every copy of it
   by its part and its label, save those said to be left out ([without]), and none
   besides. If not, this fails and says which, under [name]. *)
let held name ~of_ ?(without = []) copies =
  let said c = Printf.sprintf "%s (%s)" c.label c.part in
  let want = List.map said (view ~without of_) and have = List.map said copies in
  let lacking = List.filter (fun c -> not (List.mem c have)) want and besides = List.filter (fun c -> not (List.mem c want)) have in
  let twice = List.filter (fun c -> List.length (List.filter (( = ) c) have) > 1) (List.sort_uniq compare have) in
  if lacking <> [] || besides <> [] || twice <> [] then
    failwith
      (Printf.sprintf "%s is not the product's copies%s%s%s" name
         (if lacking = [] then "" else ": it lacks " ^ String.concat ", " lacking)
         (if besides = [] then "" else ": it has, and the product has not, " ^ String.concat ", " besides)
         (if twice = [] then "" else ": it has twice " ^ String.concat ", " twice));
  copies

(* Which node of the graph each copy built so far is (a Graph.Copy, by its id), the last
   built first; a copy's frame here is where it is in the world. *)
let said : (int * t) list ref = ref []

let join = function [] -> invalid_arg "no copies to build" | first :: rest -> List.fold_left Graph.union first rest
let distinct names = List.fold_left (fun seen name -> if List.mem name seen then seen else seen @ [ name ]) [] names

(* Every copy built where it is: each part once, from its function among [shapes], and
   put in each of its copies' frames, so a part is one shape in every view of the
   product. [images]: a part that is another's mirror image, with that other part and
   the frame that turns it over; it is a part of its own in the list, and the other's
   shape, built once for both. *)
let built ?(images = []) ~shapes copies =
  let as_built c = match List.assoc_opt c.part images with Some (part, turned) -> (part, Frame.compose c.frame turned) | None -> (c.part, c.frame) in
  let placed = List.map (fun c -> (c, as_built c)) copies in
  let of_part part =
    let these = List.filter (fun (_, (p, _)) -> p = part) placed in
    let shape = match List.assoc_opt part shapes with Some shape -> shape | None -> invalid_arg (Printf.sprintf "%s is no part among the shapes" part) in
    let made = Graph.copies (List.map (fun (_, (_, frame)) -> frame) these) shape in
    List.iter2 (fun (c, _) (g : Graph.t) -> said := (g.id, { c with frame = Frame.compose !Graph.ambient c.frame }) :: !said) these made;
    made
  in
  join (List.concat_map of_part (distinct (List.map (fun (_, (part, _)) -> part) placed)))

(* The same in the copies' groups, for the page: what is in a group itself, then the
   groups in it, each in the order its first copy is listed. [pos] is where the groups
   are said to be made, the caller's __POS__. *)
let grouped ?images pos ~shapes copies =
  let rec within depth these =
    let here = List.filter (fun c -> List.length c.groups = depth) these in
    let names = distinct (List.filter_map (fun c -> List.nth_opt c.groups depth) these) in
    (if here = [] then [] else [ built ?images ~shapes here ])
    @ List.map (fun name -> Graph.group pos name (fun () -> join (within (depth + 1) (List.filter (fun c -> List.nth_opt c.groups depth = Some name) these)))) names
  in
  join (within 0 copies)
