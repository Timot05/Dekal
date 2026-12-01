# MuthurCAD

MuthurCAD is a small CAD tool in which a part is code. You write OCaml functions that build a solid out of features, save the file, and a page in your browser redraws the part. There is no model file and no history tree to repair: the code is the part. A circuit board is written the same way, in the same project as the case it goes into.

![MuthurCAD's page showing a small synthesizer taken apart: keys, knobs, two shells, two circuit boards with their parts, the cells and their door](docs/exploded.png)

*A small synthesizer, designed in MuthurCAD and taken apart in its page: keys and knobs, two shells, two circuit boards with their copper and the parts soldered to them, the cells and their door. The list beside the picture is the model's features, by the names its code gives them.*

It is an implicit kernel: a solid is a function of space, negative inside and positive outside, and everything is read from that one function: the picture, the edges, a mesh, a cut, whether two parts run into each other.

Its command is `muthurcad` and its library `Muthurcad`. It was called mk52 until December 2026, and what was made then still works: `mk52` runs the command, a design may go on saying `open Mk52`, and a design folder's `mk52` link and `_mk52/` folder are taken as they are, the folder moved to `_muthurcad/` the first time the command runs there.

**Where it stands.** MuthurCAD is young and still changing. It has been used on one real design, the synthesizer above: an enclosure of some sixty designed parts and two circuit boards carrying some 1,800 more, on one machine, a Mac with Apple silicon. No board written by it has been made yet. Expect commands and the design language to move.

## What it does

- **Parts as code.** A part is a function that returns a solid. Features are named, nest, and sit in frames, so a feature is moved by moving its frame. Features that belong together are put in a group. A shape that is there many times over, a key, a screw, is built once and copied into each place.
- **A page that follows your editor.** Every time a file is saved the project is built again and the page redraws what is open, on the graphics card. Beside the picture is the model's list of features: each can be hidden, shown alone, or turned see-through with a knob. An assembly is drawn part by part, each from short shaders of its own that are kept until that part's code changes, so after an edit only what changed is made again.
- **Looking closer in the page.** Section cuts the picture open by a plane you slide through the model. Measure gives the distance between two points you click, with the gap or the angle between their faces. Clash fades the picture and paints red wherever one part is inside another, seen through whatever is in front.
- **Pictures and cuts without the page.** `muthurcad picture` and `muthurcad section` are made by the kernel itself, so they work in a terminal, in a script, or for an AI agent.
- **Checks.** `muthurcad clash` says which parts of an assembly run into each other, touch, or come too near, and how far. `muthurcad skins` finds faces of no thickness, where a cut did not go quite far enough. `muthurcad extract` finds every edge and corner and flags what looks unintended.
- **Circuit boards as code.** A board is built by a function, like a part: its outline a sketch, its parts placed by their footprints (written in a line of code, or read from a `.kicad_mod` file), its traces, vias and pours, its silkscreen, mask, paste and lettering. `muthurcad board` says whether every net is in one piece and no two are too near, draws it, and writes the Gerber and drill files for its maker. In the page the board is in the model where it belongs: every layer of copper at its own height inside a board you see through, the vias as tubes, and each part shown by its own STEP model where it has one.
- **Bought parts in place.** A STEP or STL file from a maker is shown with the model, where the code puts it.
- **Things to take away.** An STL mesh (`muthurcad mesh`), a DXF outline of a flat part (`muthurcad outline`), and a board's Gerber and drill files (`muthurcad board <model> gerber`).
- **Tools for AI agents.** The same kernel is offered to an agent as tools, so it can look at what it has built.

## Install

MuthurCAD is built from source for now.

**You need:** OCaml 5 and dune (tested with OCaml 5.5 and dune 3.25), and for the page a browser with WebGPU: a recent Chrome, Edge or Safari. It has only been run on macOS.

```sh
git clone https://github.com/Timot05/MUTHUR-CAD.git
cd MUTHUR-CAD
mkdir -p ~/.local/bin         # if it is not there; it must be on your PATH
./muthurcad install                # puts the muthurcad command there
```

The first run builds the tool, which takes a few seconds. To check it, `dune test` runs its tests.

**Without OCaml.** MuthurCAD can also be packed into a folder that needs nothing installed, because it can carry the OCaml compiler itself (see [A release](#a-release)). No ready-made download is published yet.

## Your first part

```sh
mkdir designs && cd designs
muthurcad init                     # this folder is a design folder now
muthurcad new lamp base            # a project, lamp/, and its first file, lamp/base.ml
muthurcad view lamp.base           # builds it and opens the page on it
```

`lamp/base.ml` starts as a plain block. Replace it with a real part:

```ocaml
(* The base of a lamp: a plate with rounded corners and a hole for the cable, and on it
   a boss for the stem to stand in. Lengths in millimetres. *)
open Muthurcad

(* An outline drawn in x and y, each side named, pulled from z = 0 up to 6. *)
let plate () =
  let outline =
    Sketch.(
      start (-25., -20.)
      |> line "front" (25., -20.) |> arc "corner" ~centre:(25., -15.) (30., -15.)
      |> line "right" (30., 15.) |> arc "corner" ~centre:(25., 15.) (25., 20.)
      |> line "back" (-25., 20.) |> arc "corner" ~centre:(-25., 15.) (-30., 15.)
      |> line "left" (-30., -15.) |> arc "corner" ~centre:(-25., -15.) (-25., -20.)
      |> close)
  in
  Sketch.extrude ~holes:[ Sketch.circle "cable hole" (18., 0.) 3. ] ~lo:0. ~hi:6. outline

(* A profile drawn in (distance from the axis, height) and turned about z. *)
let boss () =
  Sketch.revolve Sketch.(start (4., -1.) |> line "seat" (12., -1.) |> line "side" (10., 14.) |> line "top" (4., 14.) |> close ~name:"bore")

(* The part: each feature made where it is drawn, the boss then put in its place. *)
let graph () =
  let plate = Graph.feature ~colour:"#d9d4c7" __POS__ "plate" plate in
  let boss = Graph.feature ~colour:"#c8553d" ~frame:(Frame.translate (-8., 0., 6.)) __POS__ "boss" boss in
  Graph.union plate boss
```

Save the file and the page redraws:

![The lamp's base: a plate with a hole and a boss](docs/lamp.png)

Three things in it are the whole idea:

- **A sketch** is an outline of lines and arcs, each side with a name, that is pulled straight (`Sketch.extrude`) or turned about an axis (`Sketch.revolve`). Its sides become the solid's faces, by those names.
- **A feature** (`Graph.feature`) is a named step of the part. It can have a colour and a frame: the boss is drawn about its own origin and then put at (-8, 0, 6). Features made inside a feature are listed under it. **A group** (`Graph.group`) is a name around features that builds no solid of its own, so its function may return anything: `Graph.group __POS__ "holes" (fun () -> List.map hole places)` gives the list of holes back, and lists them under "holes".
- **Solids combine** with `Graph.union`, `Graph.intersection` and `Graph.subtract`.

Every function that takes `()` and returns a solid can be looked at on its own, so `lamp.base.plate` and `lamp.base.boss` are models too, beside `lamp.base` itself.

To see inside it, cut it:

```sh
muthurcad section lamp.base y=0
```

![The same part cut where y is 0](docs/lamp-cut.png)

The boss starts 1 mm inside the plate on purpose. Where two faces lie on exactly the same surface, a cut that ends level with another face for one, they leave a skin of no thickness. MuthurCAD does not draw such a skin, and `muthurcad skins` finds them and names the two faces; but it is cleaner to have one face go a little further than the other, as here.

## How a design is laid out

```
designs/                  a design folder (muthurcad init)
  lamp/                   a project: every .ml file in it is compiled together
    base.ml               the module Base to the other files, with no import
    shade.ml
  _muthurcad/                  what the tool makes: pictures, meshes, outlines
```

A model is named `<project>.<file>.<function>`, or `<project>.<file>` for a file's `graph` or its only function. Lengths are millimetres. A model must lie within 10 m of the origin.

What there is to build with is the kernel's own code, which a design folder reaches through its link `muthurcad/`, and which is written to be read:

| Module | What it gives |
|---|---|
| `Sketch` (`lib/sketch.ml`) | outlines of lines and arcs, pulled, turned, or lofted through sections; holes as loops of their own; chamfers |
| `Solid` (`lib/solid.ml`) | plane, sphere, cylinder, cone, torus |
| `Graph` (`lib/graph.ml`) | union, intersection, subtract, offset, rounded unions and intersections (fillets), features and groups, and copies of a shape (`Graph.copies`) |
| `Frame` (`lib/frame.ml`) | where a feature sits: translate, rotate, and chains of them |
| `Asset` (`lib/asset.ml`) | a STEP or STL file shown with the model |
| `Clash` (`lib/clash.ml`) | `Clash.allow "a part" "another"`: these two are meant to touch |
| `Circuit.Board` (`lib/circuit_board.ml`) | a circuit board: its outline, parts, traces, vias, pours, silkscreen and lettering |
| `Circuit.Footprint` (`lib/circuit_footprint.ml`) | the pads a part is soldered to, made in a line of code or read from a `.kicad_mod` file, with the STEP model that shows the part |
| `Circuit.Area` (`lib/circuit_area.ml`) | areas of a board's plane, joined, cut and grown: what a pour or a touch electrode is drawn with |

`models/bracket.ml` is a worked example of a part made of sketches, and `models/boards.ml` of small circuit boards.

A feature's colour is `~colour:"#rrggbb"`; two more digits, `"#rrggbbaa"`, say how much it hides of what is behind it, and the page shows it seen through that much to start with.

## Commands

| Command | What it does |
|---|---|
| `muthurcad init` | makes the folder a design folder: a dune project, a link `muthurcad` to the tool, and `.mcp.json` for an agent |
| `muthurcad new <project> <file>` | a new file with one function, a block to start from; the project's folder and build file if they are not there |
| `muthurcad open` | serves the page here if it is not served yet, and opens it in the browser (`$BROWSER`, or the system's own) |
| `muthurcad view <model>` | builds a model and shows it in the page, in front; opens the page if none is open |
| `muthurcad models` | the projects here and their functions; `muthurcad models shapes` lists the tool's own small shapes |
| `muthurcad close <model> ...` | closes those models in the page |
| `muthurcad status`, `muthurcad stop` | whether the page is served, where, and what is open; stops serving it |
| `muthurcad picture <model> [...]` | a picture made by the kernel, with no page and no graphics card: a PNG whose path is printed. `yaw=` `pitch=` `distance=` `target=x,y,z` `edges` `mesh` `paint` (each part in its own colour) `size=800x600` `out=` |
| `muthurcad extract <model> [32\|64\|128]` | its edges and corners, printed with every flag, and drawn in the page if the model is open |
| `muthurcad outline <model> [out=file.dxf]` | the outline of a flat part, a board's: the edges round its top, holes too, as the lines, arcs and circles they are, in a DXF file in mm |
| `muthurcad board <model> [board] [check [all] [fields] \| loops [front\|back\|inner1] [check] \| gerber \| picture [front\|back\|inner1\|all] [width=] [window=x0,y0,x1,y1] \| view]` | the circuit board a model builds: its nets, each in one piece or where it is open, any two nearer than the board allows, copper too near the board's edge, its pours and their islands; a side's copper, pours and all, as closed loops of lines and arcs found in the plane from its field, drawn as an SVG, and with `check` held against the field at places thrown at random; with `gerber` the files for whoever makes it, a Gerber file each for the copper of every layer, the solder mask's openings, the paste and the outline, and the holes with copper through them and without, each picture written from those loops and read back against its field (`fields`: every pair asked from the two fields in the plane, not from the shapes' numbers, to hold the one against the other); a picture of it, a net a colour; or a page that draws it on the graphics card, to pan, zoom and pick a net in |
| `muthurcad skins <model>` | its faces of no thickness: where two faces lie on one surface with air on both sides, each with the two faces and where |
| `muthurcad clash <model> [other] [gap=0.3]` | whether its parts run into each other, touch, or are nearer than the gap: every pair, and its bought parts against them; or its parts against another model's. What a design says is meant (`Clash.allow`) is listed apart |
| `muthurcad section <model> z=<n>` | a cut through it where that coordinate (`x=`, `y=` or `z=`) is that number: what is solid, each part in a colour of its own, with a scale; the other two `from:to` to look closer; `text` for the cut as letters |
| `muthurcad mesh <model> tol=0.05` | its surface as triangles attached to its creases and corners, none further than that from it and no more than that takes: a binary STL file of one solid, for a slicer, what the mesh is like, and a picture |
| `muthurcad mesh <model> [cells] [raw]` | the same in cells all of one size (32 to 256 across the model) with even triangles |
| `muthurcad brief <model>` | what an agent working on that function is told |
| `muthurcad mcp` | the kernel and the page as tools for an agent |

## For AI agents

`muthurcad init` writes a `.mcp.json` in the design folder, which offers the kernel to an agent as tools: `picture`, `section`, `clash`, `skins`, `kernel_probe` (the solid's value at points), `kernel_extract`, `viewer_state` (what you have picked, cut and measured in the page) and `feature_brief` (how to work on one function). An agent works in your editor's files and looks at the result through these, without the page.

## Two ways to build a design

A design's code is OCaml. The command turns it into models in one of two ways, and says nothing different either way.

- **By dune.** The project is compiled once into a program of its own. This needs OCaml and dune installed, and the tool's source (a design folder reaches it through its link `muthurcad`). It is what an editor's OCaml support reads, and it is what is used wherever it can be.
- **By the builder.** `embed/embed.ml` carries the OCaml compiler. It reads a project's files, checks and loads them, and builds a function by name; the command keeps it running with the project loaded and starts it again when a file has changed. This needs nothing installed. A model takes a little longer to build (the code runs as bytecode), and nothing is compiled ahead.

`MUTHURCAD_BUILDER=dune` or `MUTHURCAD_BUILDER=carried` says which; unsaid, it is dune where dune can do it, and the builder otherwise. Both build the same solids: the same faces and features, and fields that agree to rounding.

## A release

```sh
tools/release.sh              # _release/muthurcad-<system>-<machine>/
```

makes a folder that is the whole tool: `bin/muthurcad`, `bin/muthurcad-build` (the builder), `interfaces/` (the kernel's and the standard library's compiled interfaces, which the builder checks a design's code against), `web/view.html`, and the kernel's code to read. Put its `bin/` on the path, and `muthurcad init` in an empty folder makes a design folder there: marked by the file `muthurcad.design`, with a link `muthurcad` to the tool, and every folder with `.ml` files in it a project. No OCaml is needed where it is used.

On macOS the builder's one outside library (zstd, which OCaml's bytecode runtime is linked to) is carried in `bin/` beside it. The script has only been run on macOS.

## Limits

- **One machine so far.** macOS on Apple silicon, in Chrome. Linux and Windows are untried, and so are other graphics cards.
- **Still moving.** There is no version yet and nothing promises that a design written today builds unchanged next month.
- **A large assembly's first picture takes a while.** The browser compiles a short shader for every region of every part: about a minute and a half for the synthesizer, once. After that the browser keeps them and the page is up in about ten seconds, and after an edit only the part that changed is compiled again. A change to the tool itself can make every model start over.
- **Bought parts are only shown.** A STEP or STL file is not part of the solid: it cannot be cut or joined, and the clash check holds it against the designed parts by the points of its triangles only.
- **The clash check is slow on large assemblies:** about two minutes for the synthesizer. The page's Clash is at once, but coarser: it shows the skin that faces you, and lets be what is less than about a tenth of a millimetre deep on a model that size.
- **Boards have not been to a maker.** The Gerber files have been held against another tool's for the same two boards, and their copper agrees to a thousandth, but no board has been ordered from them. A pad is written as an outline, not as a flashed shape, and a pour's islands are not taken out.
- **The mesh is to a tolerance you give** (`tol=`), but what is thinner than that tolerance may be lost: a wall that thins to nothing, two faces all but on one another. The report says where, if anywhere, a triangle is further off than was asked.
- **No drawings.** There are pictures, cuts, meshes, a board's outline and its files, but no dimensioned 2D drawings and no STEP export.

## How it works, and working on MuthurCAD itself

A model's code builds a graph of pieces and choices; the kernel compiles it to one evaluator and to a shader, and the page marches a ray a pixel through that shader. [NOTES.md](NOTES.md) has the rest: how the page draws, what was measured on the way and what was learned from it, how the parts of the tool meet, and what each file holds.

MuthurCAD grew out of an earlier kernel of the same author's, `pointer_mk49`, which is not published; where the notes mention it, that is what they mean.

## Licence

MIT: see `LICENSE`.
