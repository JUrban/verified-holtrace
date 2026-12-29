#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/buffer-export.py" "$1" "$2" --machine
cp "$here/export-slot.c" "$2/export_slot.c"
cp "$here/machine-index.c" "$2/machine_index.c"
cd "$2"
echo 'let () = ()' >export_cache.ml
ocamlc -ccopt -O3 -c export_cache.ml export_slot.c machine_index.c
ocamlmklib -o export_cache export_cache.cmo export_slot.o machine_index.o
