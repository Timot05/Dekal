(* Circuit boards, written as code like any other part.

   A solid is a function of space, below zero inside. Copper is the same thing in the
   board's plane: a pad, a stretch of trace and a via are each the distance to their
   outline. So what the kernel does with a solid it does with copper: a trace is a
   sketch line given a width, the clearance between two nets is the clearance between
   two solids, and a pour is one formula, the board less every other net's copper
   grown by the clearance.

     let lights () =
       Circuit.Board.make "lights" (Circuit.Board.rect 30. 20.) (fun () ->
           Circuit.Board.part "J1" ~at:(5., 12.) (Circuit.Footprint.header 2);
           Circuit.Board.part "R1" ~at:(14., 12.) Circuit.Footprint.r0603;
           Circuit.Board.net "VCC" [ "J1.1"; "R1.1" ];
           Circuit.Board.trace [ Circuit.Board.pin "J1.1"; Circuit.Board.pin "R1.1" ])

   A board is built by a function, as a part is, in the frame and the feature it is
   called in; what comes back is the board as a solid, a plate with its holes, to be a
   part of an assembly. Inside the function a part, a trace and a via are made where
   the kernel's frames put them (Graph.within, a feature's frame), a frame turned over
   being the board's back; and the board itself goes with whatever model it is built
   in, and muthurcad board <model> checks it, draws it and opens it in a page.

   Each of these is a file of its own, circuit_<name>.ml: under one name here so that
   none of them is taken for a file of a project that has opened Muthurcad. *)
module Copper = Circuit_copper
module Footprint = Circuit_footprint
module Board = Circuit_board
module Pour = Circuit_pour
module Check = Circuit_check
module Draw = Circuit_draw
module Page = Circuit_page
module Font = Circuit_font
module Area = Circuit_area
module Loops = Circuit_loops
module Gerber = Circuit_gerber
