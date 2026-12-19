#!/bin/bash
# Trace the bootstrap and the unmodified component proof from an empty file.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/prepare-replay.sh
cd build
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
export HOLLIGHT_DIR=$base/replay-hol
export HOLTRACE_SAVE=$base/frame-export.50.tmp
ulimit -v 18874368
cd s2n-bignum
taskset -c "${CPU:-18}" /usr/bin/time -v "$HOLLIGHT_DIR/ocaml-hol" \
    -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR" >../frame-export.log 2>&1 <<'ML'
let ht_measure_export name =
  Printf.printf "HT_STAGE %s %d %.3f\n%!" name
    (let fd = open_in_bin (Sys.getenv "HOLTRACE_SAVE") in let n = in_channel_length fd in close_in fd; n) (Sys.time());;
ht_measure_export "core";;
needs "x86/proofs/base.ml";;
ht_measure_export "x86";;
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
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' frame-export.log ||
    ! grep -axE '(# *)?FRAME_EXPORTED' frame-export.log; then
    tail -40 frame-export.log
    exit 1
fi
mv "$HOLTRACE_SAVE" frame-export.50
grep -a 'HT_STAGE ' frame-export.log
sha256sum frame-export.50
