#!/bin/bash
# Compile the original restore worker with HOL Light's native library build.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/prepare-replay.sh
base=$PWD/build
mkdir -p "$base/self"
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
unset HOLTRACE_SAVE
work=$(mktemp -d "$base/self/kernel-XXXXXXXX")
cp -R --reflink=auto "$base/replay-hol/." "$work/"
cmp "$work/fusion.ml" "$base/hol-light/fusion.ml"
cmp "$work/holtrace_restore.ml" "$base/holtrace-20261122/holtrace_restore.ml"
{ echo 'open Hol_lib;;'; cat benchmark/candle/identity.ml scripts/machine_replay.ml; } >"$work/replay.ml"
# Optional change in the reader only. Stdlib.compare can skip physically
# shared subterms. See equals_thm in fusion.ml. Keep all assertions enabled.
test "$(grep -Fc 'assert((hhh,c) = dest_thm(thm))' "$work/holtrace_restore.ml")" = 1
{ echo 'open Hol_lib;;'
  sed 's/assert((hhh,c) = dest_thm(thm))/assert(Stdlib.compare (hhh,c) (dest_thm thm) = 0)/' \
      "$work/holtrace_restore.ml"
  cat benchmark/candle/identity.ml scripts/machine_replay.ml
} >"$work/shared.ml"
grep -qF 'assert(Stdlib.compare (hhh,c) (dest_thm thm) = 0)' "$work/shared.ml"
cd "$work"
ulimit -s 262144
make hol_lib.cmxa
ocamlfind ocamlopt -package zarith -linkpkg hol_lib.cmxa replay.ml -o replay
cp replay "$base/self/replay"

ocamlfind ocamlopt -pp "camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I . pa_j.cmo" \
    -package zarith -linkpkg hol_lib.cmxa shared.ml -o replay-compare
cp replay-compare "$base/self/replay-compare"
