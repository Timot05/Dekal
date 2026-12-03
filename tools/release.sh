#!/bin/sh
# A release of Dekal for the system it is made on: a folder that is the whole tool, to be
# used where no OCaml is installed.
#
#   bin/dekal              the command
#   bin/dekal-build        the builder: it carries the compiler, and reads a design's code
#   interfaces/           what the builder checks that code against: the kernel's
#                         compiled interfaces, and the standard library's
#   web/view.html         the page
#   web/board.html        the page a circuit board is looked at in
#   lib/                  the kernel's code, to read: a design folder reaches it
#                         through its link dekal
#   test/shapes/bracket.ml  a worked example
#
#   tools/release.sh [folder]     the folder must not be there yet; unsaid, it is
#                                 _release/dekal-<system>-<machine>
set -e
home=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$home"
out=${1:-_release/dekal-$(uname -s | tr '[:upper:]' '[:lower:]')-$(uname -m)}
if [ -e "$out" ]; then echo "$out is there already: remove it, or name another folder" >&2; exit 1; fi
dune build cli/main.exe embed/embed.bc.exe
mkdir -p "$out/bin" "$out/interfaces/kernel" "$out/interfaces/ocaml" "$out/web" "$out/lib" "$out/test/shapes"
cp _build/default/cli/main.exe "$out/bin/dekal"
cp _build/default/embed/embed.bc.exe "$out/bin/dekal-build"
chmod 755 "$out/bin/dekal" "$out/bin/dekal-build"
cp _build/default/lib/.dekal.objs/byte/*.cmi "$out/interfaces/kernel/"
cp "$(ocamlc -where)"/*.cmi "$out/interfaces/ocaml/"
cp web/view.html web/board.html "$out/web/"
cp lib/*.ml "$out/lib/"
cp test/shapes/bracket.ml "$out/test/shapes/"
mkdir -p "$out/docs"
cp README.md LICENSE "$out/"
cp docs/*.png "$out/docs/"
# The builder is bytecode, and OCaml's bytecode runtime is linked to the zstd library
# where OCaml was built with it. On macOS that library is carried along, and the builder
# told to look for it beside itself; the change is then signed, as the system asks.
if [ "$(uname -s)" = Darwin ]; then
  zstd=$(otool -L "$out/bin/dekal-build" | awk '/libzstd/ { print $1 }')
  if [ -n "$zstd" ]; then
    cp "$zstd" "$out/bin/"
    install_name_tool -change "$zstd" "@executable_path/$(basename "$zstd")" "$out/bin/dekal-build"
    codesign --force -s - "$out/bin/dekal-build" 2>/dev/null
  fi
fi
echo "$out"
