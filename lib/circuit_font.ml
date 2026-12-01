(* Lettering as strokes: a word drawn with a pen of a width, each letter a few lines.
   For a board's silkscreen, and for words left bare in its mask or its copper, where a
   letter is only ever a line of a width.

   A letter is drawn in a box 4 wide and 6 high, from its foot; the next one starts 6
   further on. A small letter is the capital at seven tenths. What there is no letter
   for is a box. A word is read as UTF-8: a letter is one sign of it, however many bytes,
   and besides the plain ones there are the three more of Norwegian and Danish. *)

let glyph = function
  | 'A' -> [ [ (0, 0); (0, 4); (2, 6); (4, 4); (4, 0) ]; [ (0, 2); (4, 2) ] ]
  | 'B' -> [ [ (0, 0); (0, 6); (3, 6); (4, 5); (4, 4); (3, 3); (0, 3) ]; [ (3, 3); (4, 2); (4, 1); (3, 0); (0, 0) ] ]
  | 'C' -> [ [ (4, 5); (3, 6); (1, 6); (0, 5); (0, 1); (1, 0); (3, 0); (4, 1) ] ]
  | 'D' -> [ [ (0, 0); (0, 6); (2, 6); (4, 4); (4, 2); (2, 0); (0, 0) ] ]
  | 'E' -> [ [ (4, 6); (0, 6); (0, 0); (4, 0) ]; [ (0, 3); (3, 3) ] ]
  | 'F' -> [ [ (4, 6); (0, 6); (0, 0) ]; [ (0, 3); (3, 3) ] ]
  | 'G' -> [ [ (4, 5); (3, 6); (1, 6); (0, 5); (0, 1); (1, 0); (3, 0); (4, 1); (4, 3); (2, 3) ] ]
  | 'H' -> [ [ (0, 0); (0, 6) ]; [ (4, 0); (4, 6) ]; [ (0, 3); (4, 3) ] ]
  | 'I' -> [ [ (1, 0); (3, 0) ]; [ (2, 0); (2, 6) ]; [ (1, 6); (3, 6) ] ]
  | 'J' -> [ [ (0, 1); (1, 0); (3, 0); (4, 1); (4, 6) ] ]
  | 'K' -> [ [ (0, 0); (0, 6) ]; [ (4, 6); (0, 2) ]; [ (1, 3); (4, 0) ] ]
  | 'L' -> [ [ (0, 6); (0, 0); (4, 0) ] ]
  | 'M' -> [ [ (0, 0); (0, 6); (2, 3); (4, 6); (4, 0) ] ]
  | 'N' -> [ [ (0, 0); (0, 6); (4, 0); (4, 6) ] ]
  | 'O' -> [ [ (1, 0); (0, 1); (0, 5); (1, 6); (3, 6); (4, 5); (4, 1); (3, 0); (1, 0) ] ]
  | 'P' -> [ [ (0, 0); (0, 6); (3, 6); (4, 5); (4, 4); (3, 3); (0, 3) ] ]
  | 'Q' -> [ [ (1, 0); (0, 1); (0, 5); (1, 6); (3, 6); (4, 5); (4, 1); (3, 0); (1, 0) ]; [ (2, 2); (4, 0) ] ]
  | 'R' -> [ [ (0, 0); (0, 6); (3, 6); (4, 5); (4, 4); (3, 3); (0, 3) ]; [ (2, 3); (4, 0) ] ]
  | 'S' -> [ [ (4, 5); (3, 6); (1, 6); (0, 5); (0, 4); (1, 3); (3, 3); (4, 2); (4, 1); (3, 0); (1, 0); (0, 1) ] ]
  | 'T' -> [ [ (0, 6); (4, 6) ]; [ (2, 6); (2, 0) ] ]
  | 'U' -> [ [ (0, 6); (0, 1); (1, 0); (3, 0); (4, 1); (4, 6) ] ]
  | 'V' -> [ [ (0, 6); (2, 0); (4, 6) ] ]
  | 'W' -> [ [ (0, 6); (1, 0); (2, 3); (3, 0); (4, 6) ] ]
  | 'X' -> [ [ (0, 0); (4, 6) ]; [ (0, 6); (4, 0) ] ]
  | 'Y' -> [ [ (0, 6); (2, 3); (4, 6) ]; [ (2, 3); (2, 0) ] ]
  | 'Z' -> [ [ (0, 6); (4, 6); (0, 0); (4, 0) ] ]
  | '0' -> [ [ (1, 0); (0, 1); (0, 5); (1, 6); (3, 6); (4, 5); (4, 1); (3, 0); (1, 0) ]; [ (1, 1); (3, 5) ] ]
  | '1' -> [ [ (1, 5); (2, 6); (2, 0) ]; [ (1, 0); (3, 0) ] ]
  | '2' -> [ [ (0, 5); (1, 6); (3, 6); (4, 5); (4, 4); (0, 0); (4, 0) ] ]
  | '3' -> [ [ (0, 5); (1, 6); (3, 6); (4, 5); (4, 4); (3, 3); (1, 3) ]; [ (3, 3); (4, 2); (4, 1); (3, 0); (1, 0); (0, 1) ] ]
  | '4' -> [ [ (3, 0); (3, 6); (0, 2); (4, 2) ] ]
  | '5' -> [ [ (4, 6); (0, 6); (0, 3); (3, 3); (4, 2); (4, 1); (3, 0); (1, 0); (0, 1) ] ]
  | '6' -> [ [ (4, 5); (3, 6); (1, 6); (0, 5); (0, 1); (1, 0); (3, 0); (4, 1); (4, 2); (3, 3); (0, 3) ] ]
  | '7' -> [ [ (0, 6); (4, 6); (1, 0) ] ]
  | '8' -> [ [ (1, 3); (0, 4); (0, 5); (1, 6); (3, 6); (4, 5); (4, 4); (3, 3); (1, 3); (0, 2); (0, 1); (1, 0); (3, 0); (4, 1); (4, 2); (3, 3) ] ]
  | '9' -> [ [ (0, 1); (1, 0); (3, 0); (4, 1); (4, 5); (3, 6); (1, 6); (0, 5); (0, 4); (1, 3); (4, 3) ] ]
  | ' ' -> []
  | '-' -> [ [ (1, 3); (3, 3) ] ]
  | '+' -> [ [ (0, 3); (4, 3) ]; [ (2, 1); (2, 5) ] ]
  | '.' -> [ [ (2, 0); (2, 0) ] ]
  | ',' -> [ [ (2, 1); (1, -1) ] ]
  | ':' -> [ [ (2, 1); (2, 1) ]; [ (2, 4); (2, 4) ] ]
  | '/' -> [ [ (0, 0); (4, 6) ] ]
  | '#' -> [ [ (1, 0); (1, 6) ]; [ (3, 0); (3, 6) ]; [ (0, 2); (4, 2) ]; [ (0, 4); (4, 4) ] ]
  | '(' -> [ [ (3, 6); (2, 4); (2, 2); (3, 0) ] ]
  | ')' -> [ [ (1, 6); (2, 4); (2, 2); (1, 0) ] ]
  | '_' -> [ [ (0, 0); (4, 0) ] ]
  | '=' -> [ [ (0, 2); (4, 2) ]; [ (0, 4); (4, 4) ] ]
  | '*' -> [ [ (2, 1); (2, 5) ]; [ (0, 2); (4, 4) ]; [ (0, 4); (4, 2) ] ]
  | '\'' -> [ [ (2, 6); (2, 4) ] ]
  | '!' -> [ [ (2, 6); (2, 2) ]; [ (2, 0); (2, 0) ] ]
  | '?' -> [ [ (0, 5); (1, 6); (3, 6); (4, 5); (4, 4); (2, 2) ]; [ (2, 0); (2, 0) ] ]
  | '%' -> [ [ (0, 0); (4, 6) ]; [ (1, 5); (1, 5) ]; [ (3, 1); (3, 1) ] ]
  | '<' -> [ [ (4, 6); (0, 3); (4, 0) ] ]
  | '>' -> [ [ (0, 6); (4, 3); (0, 0) ] ]
  | _ -> [ [ (0, 0); (4, 0); (4, 6); (0, 6); (0, 0) ] ]

(* A word's signs, each by its number (Unicode's): a byte that is no sign's is one that
   has no letter. *)
let signs word =
  let rec go i = if i >= String.length word then [] else let d = String.get_utf_8_uchar word i in Uchar.to_int (Uchar.utf_decode_uchar d) :: go (i + Uchar.utf_decode_length d) in
  go 0

(* Whether a sign is a small letter, and the capital of it: of the plain letters and of
   those with a mark (Latin-1, where a small one is 32 after its capital). *)
let small c = (c >= Char.code 'a' && c <= Char.code 'z') || (c >= 0xE0 && c <= 0xFE && c <> 0xF7)
let capital c = if small c then c - 32 else c

(* A sign's strokes: a plain one's, or Ø (an O struck through), Å (an A with a ring on it)
   and Æ. *)
let sign c =
  match c with
  | 0xD8 -> glyph 'O' @ [ [ (0, 0); (4, 6) ] ]
  | 0xC5 -> glyph 'A' @ [ [ (2, 6); (1, 7); (2, 8); (3, 7); (2, 6) ] ]
  | 0xC6 -> [ [ (0, 0); (2, 6); (4, 6) ]; [ (2, 6); (2, 0); (4, 0) ]; [ (1, 3); (4, 3) ] ]
  | c when c < 128 -> glyph (Char.chr c)
  | _ -> glyph '\000'

(* How wide a word is, its letters [size] high. *)
let width ~size word = match List.length (signs word) with 0 -> 0. | n -> size /. 6. *. float_of_int ((6 * n) - 2)

(* A word as lines through places, its capitals [size] high, its middle at the origin:
   each a stroke of the pen, a single place where it is a dot. *)
let strokes ~size word =
  let unit = size /. 6. in
  let left = -0.5 *. width ~size word and foot = -0.5 *. size in
  List.concat
    (List.mapi
       (fun i c ->
         let k = if small c then 0.7 else 1. and x0 = left +. (6. *. unit *. float_of_int i) in
         List.map (List.map (fun (x, y) -> (x0 +. (k *. unit *. float_of_int x), foot +. (k *. unit *. float_of_int y)))) (sign (capital c)))
       (signs word))
