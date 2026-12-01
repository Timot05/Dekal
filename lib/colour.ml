(* A colour, as a model's code says it and as the page takes it: "#rrggbb" in the code,
   red, green and blue from 0 to 1 after. "#rrggbbaa" says besides how much of what is
   behind it a thing of that colour hides (hides): the page shows it seen through so
   much at first, as its knob in the list would. *)
type t = float * float * float

let part s i = int_of_string_opt ("0x" ^ String.sub s i 2)
let written s = (String.length s = 7 || String.length s = 9) && s.[0] = '#' && (String.length s = 7 || part s 7 <> None)

let of_string s : t =
  match if written s then (part s 1, part s 3, part s 5) else (None, None, None) with
  | Some r, Some g, Some b -> (float r /. 255., float g /. 255., float b /. 255.)
  | _ -> failwith (Printf.sprintf "%S is not a colour: one is written #rrggbb, as #d9d4c7, or #rrggbbaa to be seen through, as #13141780" s)

(* How much a thing of the colour [s] hides, where it says so and that is less than all. *)
let hides s = if String.length s = 9 then match part s 7 with Some a when a < 255 -> Some (float a /. 255.) | _ -> None else None
