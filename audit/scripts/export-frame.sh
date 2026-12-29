#!/bin/bash
# Trace the bootstrap and the unmodified component proof from an empty file.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/prepare-replay.sh
cd build
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
export HOLLIGHT_DIR=$base/replay-hol
name=frame-export
if [[ ${BUFFERED:-0} == 1 || ${INDEXED:-0} == 1 || ${IDENTITY:-0} == 1 ]]; then
    name=frame-buffered
    work=$(mktemp -d "$base/exp-XXXXXXXX")
    args=()
    if [[ ${IDENTITY:-0} == 1 ]]; then
        name=frame-identity
        args=(--identity)
    elif [[ ${INDEXED:-0} == 1 ]]; then
        name=frame-indexed
        args=(--indexed)
    fi
    python3 ../scripts/buffer-export.py "$HOLLIGHT_DIR" "$work/hol" "${args[@]}"
    if [[ $name == frame-indexed || $name == frame-identity ]]; then
        (cd "$work/hol"
         cp "$base/../scripts/export-slot.c" export_slot.c
         echo 'let () = ()' >export_cache.ml
         ocamlc -c export_cache.ml export_slot.c
         ocamlmklib -o export_cache export_cache.cmo export_slot.o)
        export CAML_LD_LIBRARY_PATH="$work/hol:$CAML_LD_LIBRARY_PATH"
    fi
    cmp "$HOLLIGHT_DIR/fusion.ml" "$work/hol/fusion.ml"
    export HOLLIGHT_DIR=$work/hol
fi
export HOLTRACE_SAVE=$base/$name.50.tmp
ulimit -v 18874368
cd s2n-bignum
taskset -c "${CPU:-18}" /usr/bin/time -v "$HOLLIGHT_DIR/ocaml-hol" \
    -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR" >"../$name.log" 2>&1 <<'ML'
let ht_measure_export name =
  flush_all();
  Printf.printf "HT_STAGE %s %d %.3f\n%!" name
    (let fd = open_in_bin (Sys.getenv "HOLTRACE_SAVE") in let n = in_channel_length fd in close_in fd; n) (Sys.time());;
ht_measure_export "core";;
needs "x86/proofs/base.ml";;
ht_measure_export "x86";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/record.ml";;
ht_measure_export "record";;
needs "../../proof/frame.ml";;
ht_measure_export "frame";;
let () =
  check_axioms();
  if hyp HT_FRAME_SUBROUTINE <> [] || frees(concl HT_FRAME_SUBROUTINE) <> [] ||
     not(aconv (concl HT_FRAME_SUBROUTINE) ht_frame_spec) then failwith "incorrect framer";
  holtrace_nameonethm ("HT_FRAME_SUBROUTINE",HT_FRAME_SUBROUTINE);
  holtrace_stop();
  print_endline "FRAME_EXPORTED";;
ML
cd ..
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$name.log" ||
    ! grep -axE '(# *)?FRAME_EXPORTED' "$name.log"; then
    tail -40 "$name.log"
    exit 1
fi
mv "$HOLTRACE_SAVE" "$name.50"
grep -a 'HT_STAGE ' "$name.log"
sha256sum "$name.50"
