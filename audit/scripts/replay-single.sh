#!/bin/bash
# Replay one native trace in a fresh HOL Light kernel, allowing definitions
# and type definitions but neither imports nor new axioms.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
export HOLLIGHT_DIR=$base/replay-hol
test -f "$HOLLIGHT_DIR/INSTALLED-HOLTrace" || { echo 'Run make replay first.' >&2; exit 1; }
cmp holtrace-20261122/holtrace_restore.ml "$HOLLIGHT_DIR/holtrace_restore.ml"
export HT_SINGLE_FILE=${1:-fermat-pruned.50}
test -s "$HT_SINGLE_FILE"
log=single-hol.log
ulimit -v 46137344
taskset -c "${CPU:-18}" /usr/bin/time -v "$HOLLIGHT_DIR/ocaml-hol" \
    -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR" >"$log" 2>&1 <<'ML'
let target = `!(n:num) (x:num) (y:num) (z:num).
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)`;;
let replay_single () =
  let before = axioms() in
  check_axioms();
  holtrace_link_hook := (fun _ -> failwith "import forbidden");
  (* Timing hook, allow new axioms, allow new definitions, compare claims. *)
  holtrace_restore_worker (fun () -> 0.0) false true true [] (Sys.getenv "HT_SINGLE_FILE");
  let th = holtrace_restore_name2thm "FERMAT_LAST_THEOREM" in
  if dest_thm th <> ([],target) then failwith "wrong FLT conclusion";
  if axioms() <> before then failwith "axioms changed";
  check_axioms();
  print_thm th; print_newline();
  print_endline "SINGLE_REPLAY_OK";;
replay_single();;
ML
if grep -aE '(^|# *)(Exception:|Error:|Error in included file)' "$log"; then exit 1; fi
grep -aFx 'axioms: 3 = matching 3 + creating 0' "$log"
grep -aEx '(# *)?SINGLE_REPLAY_OK' "$log"
