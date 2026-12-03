(* Circuit boards to try the tool on, each a model: the board made solid, with the board
   itself beside it for dekal board (lib/circuit.ml).

   - lights: an eight-legged chip told what to do over two wires, with three lights.
     J1 brings in power and the wires (from the top: 5 V, SDA, SCL, ground); R1 and R2
     pull the wires up; C1 is the chip's capacitor; SW1 takes RESET to ground; R3 to R5
     and D1 to D3 are a resistor and a light on each output. Ground is poured over
     both sides and joined by vias, and the supply reaches R2 round the back.
   - blink: a header, a resistor and a light. blink-broken is the same with two faults
     put in for the checks to find: the via left out, so ground is in two pieces, and
     a trace of the supply run past the light's pad too near. blink-cut has ground
     poured over the back and a trace of the supply across it, which cuts the pour in
     two and leaves a corner that reaches nothing. *)
open Dekal
module B = Circuit.Board
module F = Circuit.Footprint

let lo = [| -3.; -3.; -4. |] and hi = [| 47.; 33.; 3. |]

(* the box a board's model is looked at in: the larger one's own *)
let box = function "plane" -> ([| -3.; -3.; -4. |], [| 123.; 83.; 3. |]) | _ -> (lo, hi)

let back = Circuit.Copper.Back

let lights () =
  (* the plate painted as its mask is: the board as it is made *)
  Graph.feature ~colour:"#12543a" __POS__ "board" @@ fun () ->
  B.make ~coat:(0.07, 0.33, 0.23) "lights" (B.rounded_rect 44. 30. 3.) (fun () ->
      List.iter B.hole [ (3.5, 3.5); (40.5, 3.5); (3.5, 26.5); (40.5, 26.5) ];
      (* the silkscreen: the board's name, what each of the header's pins is, and a number by each light *)
      B.text ~size:1.6 (22., 26.5) "LIGHTS";
      List.iteri (fun k word -> B.text ~size:0.9 (8.2, 22.81 -. (2.54 *. float_of_int k)) word) [ "5V"; "SDA"; "SCL"; "GND" ];
      List.iter (fun (k, y) -> B.text ~size:1. (41.6, y +. 1.6) (string_of_int k)) [ (1, 20.); (2, 15.); (3, 10.) ];
      (* and on the back, where it reads from the back *)
      B.text ~side:back ~size:1.2 (22., 3.) "dekal";
      B.part "J1" ~at:(4.5, 19.) (F.header 4);
      B.part "U1" ~at:(20., 15.) F.soic8;
      B.part "C1" ~at:(26., 18.5) F.r0603;
      (* stood on end: pad 1 below, pad 2 above *)
      B.part "R1" ~at:(9., 18.2) ~turn:90. F.r0603;
      B.part "R2" ~at:(9., 11.9) ~turn:90. F.r0603;
      B.part "SW1" ~at:(14., 6.) F.button;
      let rows = [ (1, 20.); (2, 15.); (3, 10.) ] in
      List.iter
        (fun (k, y) ->
          B.part (Printf.sprintf "R%d" (k + 2)) ~at:(33., y) F.r0603;
          (* turned round: its anode, pad 2, towards the resistor *)
          B.part (Printf.sprintf "D%d" k) ~at:(38., y) ~turn:180. F.led0603)
        rows;
      B.net "VCC" [ "J1.1"; "U1.8"; "C1.1"; "R1.2"; "R2.1" ];
      B.net "SDA" [ "J1.2"; "U1.1"; "R1.1" ];
      B.net "SCL" [ "J1.3"; "U1.2"; "R2.2" ];
      B.net "RESET" [ "U1.3"; "SW1.2" ];
      B.net "GND" [ "J1.4"; "U1.4"; "C1.2"; "SW1.1"; "D1.1"; "D2.1"; "D3.1" ];
      B.net "OUT1" [ "U1.7"; "R3.1" ];
      B.net "OUT2" [ "U1.6"; "R4.1" ];
      B.net "OUT3" [ "U1.5"; "R5.1" ];
      B.net "LIT1" [ "R3.2"; "D1.2" ];
      B.net "LIT2" [ "R4.2"; "D2.2" ];
      B.net "LIT3" [ "R5.2"; "D3.2" ];
      let pin = B.pin in
      (* the supply: along the top to the capacitor and the chip, up from R1, and round the back to R2 *)
      B.on "VCC" (fun () ->
          B.trace [ pin "J1.1"; (4.5, 21.5); (25.175, 21.5); pin "C1.1" ];
          B.trace [ pin "U1.8"; (23.6, 16.905); pin "C1.1" ];
          B.trace [ pin "R1.2"; (9., 21.5) ];
          B.trace ~side:back [ pin "J1.1"; (2.2, 19.); (2.2, 9.5); (9., 9.5) ];
          B.via (9., 9.5);
          B.trace [ (9., 9.5); pin "R2.1" ]);
      (* the two wires, each with its resistor's other end on it; a trace is of the net of the pad it ends on *)
      B.trace [ pin "J1.2"; (12., 16.46); (12.445, 16.905); pin "U1.1" ];
      B.trace [ pin "R1.1"; (9., 16.46) ];
      B.trace [ pin "J1.3"; (10.5, 13.92); (12.215, 15.635); pin "U1.2" ];
      B.trace [ pin "R2.2"; (9., 13.92) ];
      B.trace [ pin "U1.3"; (15.9, 14.365); (15.9, 7.5); pin "SW1.2" ];
      (* the outputs fan out to the right *)
      B.trace [ pin "U1.7"; (28., 15.635); (28., 19.); (29., 20.); pin "R3.1" ];
      B.trace [ pin "U1.6"; (30.5, 14.365); (31.135, 15.); pin "R4.1" ];
      B.trace [ pin "U1.5"; (28., 13.095); (28., 11.); (29., 10.); pin "R5.1" ];
      List.iter (fun (k, _) -> B.trace [ pin (Printf.sprintf "R%d.2" (k + 2)); pin (Printf.sprintf "D%d.2" k) ]) rows;
      (* ground: each pad a short way to a via, and the pours do the rest *)
      B.on "GND" (fun () ->
          let ground from via = B.trace [ from; via ]; B.via via in
          ground (pin "U1.4") (17.3, 11.6);
          ground (pin "C1.2") (26.825, 17.2);
          ground (pin "SW1.1") (9.4, 6.);
          List.iter (fun (k, y) -> ground (pin (Printf.sprintf "D%d.1" k)) (40.4, y)) rows;
          List.iter B.via [ (22., 5.); (30., 25.); (14., 25.); (36., 5.) ];
          B.pour ~side:Circuit.Copper.Front ~edge:0.4 ();
          B.pour ~side:back ~edge:0.4 ()))

(* [how]: `Whole, `Broken or `Cut. *)
let blink how () =
  B.make (match how with `Whole -> "blink" | `Broken -> "blink-broken" | `Cut -> "blink-cut") (B.rect 30. 20.) (fun () ->
      B.part "J1" ~at:(5., 12.) (F.header 2);
      B.part "R1" ~at:(14., 12.) F.r0603;
      (* turned round, so its anode (pad 2) faces the resistor *)
      B.part "D1" ~at:(22., 12.) ~turn:180. F.led0603;
      B.net "VCC" [ "J1.1"; "R1.1" ];
      B.net "LED" [ "R1.2"; "D1.2" ];
      B.net "GND" [ "D1.1"; "J1.2" ];
      let pin = B.pin and via = (26., 12.) in
      B.trace [ pin "J1.1"; pin "R1.1" ];
      B.trace [ pin "R1.2"; pin "D1.2" ];
      (* out of the cathode to a via, and home on the back: by a trace, or by a pour *)
      B.on "GND" (fun () ->
          B.trace [ pin "D1.1"; via ];
          if how <> `Broken then B.via via;
          match how with
          | `Whole | `Broken -> B.trace ~side:back [ via; (26., 6.); (5., 6.); pin "J1.2" ]
          | `Cut -> B.pour ~side:back ());
      B.on "VCC" (fun () ->
          if how = `Cut then begin
            (* as near the edge as copper may come (0.2), which is nearer than the pour does (0.3): so it is cut *)
            B.trace ~side:back [ pin "J1.1"; (12., 12.); (12., 0.35) ];
            B.trace ~side:back [ (12., 12.); (12., 19.65); (2., 19.65); (2., 16.); (0.35, 16.) ]
          end;
          if how = `Broken then B.trace [ pin "J1.1"; (5., 15.); (21.2, 15.); (21.2, 12.7) ]))

(* A board to try fills on: 120 by 80, rows of traces and vias of a handful of nets,
   headers whose first pin is ground, and ground poured over the back with a relief at
   those pins. Some 3,000 pieces of copper, as a dense part of a real board has. *)
let plane () =
  B.make ~coat:(0.07, 0.33, 0.23) ~clearance:0.15 "plane" (B.rect 120. 80.) (fun () ->
      let nets = [| "A"; "B"; "C"; "D"; "E"; "F"; "G" |] in
      for k = 0 to 9 do
        let name = Printf.sprintf "J%d" k in
        B.part name ~at:(6. +. (12. *. float_of_int k), 74.) (F.header 2);
        B.net (Printf.sprintf "GND%d" k) [];
        B.net "GND" [ name ^ ".1" ]
      done;
      for row = 0 to 29 do
        let y = 4. +. (2.2 *. float_of_int row) in
        for k = 0 to 39 do
          let x = 3. +. (2.9 *. float_of_int k) and net = nets.((row + k) mod 7) in
          B.on net (fun () ->
              B.trace ~side:back ~width:0.2 [ (x, y); (x +. 1.6, y +. 0.6); (x +. 2.2, y +. 0.6) ];
              B.via (x, y))
        done
      done;
      B.pour ~net:"GND" ~side:back ~edge:0.3 ~clearance:0.2 ~relief:(0.5, 0.5) ())

(* A board to see a fill beside copper that is an area: on the back an electrode of its
   own net, a disc joined to a bar with a round opening in it, an area of ground's own,
   and a trace; and ground poured over the back. The pour keeps as clear of the electrode
   as of the trace, in the opening too, and runs into ground's own area. *)
let touch () =
  let module A = Circuit.Area in
  B.make ~clearance:0.2 "touch" (B.rect 40. 30.) (fun () ->
      B.part "J" ~at:(5., 26.) (F.header 2);
      B.net "GND" [ "J.1" ];
      B.net "PAD" [ "J.2" ];
      B.region ~net:"PAD" ~side:back "the electrode" (A.sub (A.union (A.disc (12., 12.) 6.) (A.box (20., 12.) (6., 3.))) (A.disc (12., 12.) 2.));
      B.region ~net:"GND" ~side:back "ground's own" (A.box ~corner:1. (32., 22.) (4., 3.));
      B.trace ~net:"SIG" ~side:back ~width:0.3 [ (4., 4.); (36., 4.) ];
      B.pour ~net:"GND" ~side:back ~edge:0.4 ~clearance:0.3 ~islands:true ())

let all = [ ("plane", plane); ("touch", touch); ("lights", lights); ("blink", blink `Whole); ("blink-broken", blink `Broken); ("blink-cut", blink `Cut) ]
