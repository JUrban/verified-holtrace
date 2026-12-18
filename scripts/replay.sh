#!/bin/bash
# Cross-check the exact native theorem against a fresh unmodified kernel.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
if ! test -f replay-hol/INSTALLED-HOLTrace; then
    mkdir -p replay-hol
    git -C hol-light archive HEAD | tar xf - -C replay-hol
    (cd holtrace-20261122 && python3 install-worker install "$base/replay-hol")
    make -C replay-hol
fi
export HOLLIGHT_DIR=$base/replay-hol
"$HOLLIGHT_DIR/ocaml-hol" -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR" > replay.log 2>&1 <<'ML'
let saved = axioms(),definitions(),types(),constants();;
loadt "../benchmark/candle/identity.ml";;
loadt "../benchmark/candle/expected.ml";;
loadt "../benchmark/candle/flt.ml";;
let expected_flt = `!(n:num) (x:num) (y:num) (z:num).
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)`;;
if ht_tm expected_flt <> flt_target then failwith "incorrect FLT statement"
else print_endline "FLT_TARGET_OK";;
let check_probe_statement (th,text) =
  if hyp th <> [] || ht_tm (concl th) <> text then failwith "incorrect probe statement";;
List.iter check_probe_statement
 [ETA_AX,eta;SELECT_AX,select_axiom;INFINITY_AX,infinity;ONE_OR_PRIME,prime]; print_endline "PROBE_TARGETS_OK";;

let verify file i =
  holtrace_restore !theorems file;
  let th = holtrace_restore_id2thm i in
  if dest_thm th <> ([],`(\p:bool. p) p = p`) then failwith "wrong statement";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  print_thm th; print_newline();;
verify "../tests/derive.50" 4; verify "../tests/refl.50" 2; verify "../tests/eight.50" 8; verify "../tests/unary.50" 2; verify "../tests/binary.50" 4; verify "../tests/seven.50" 8; verify "../tests/abs.50" 6; check_axioms(); print_endline "BETA_REPLAY_OK";;
verify "../tests/pure.50" 10; if not (equals_thm (holtrace_restore_name2thm "HT_PURE_BETA") (holtrace_restore_id2thm 10)) then failwith "wrong pure export" else (check_axioms(); print_endline "PURE_REPLAY_OK");;
let check_order () =
  holtrace_restore !theorems "../tests/order.50";
  if dest_thm (holtrace_restore_id2thm 2) <>
     ([`a:bool`;`(a:bool) = z`],`z:bool`) then failwith "wrong ordered claim";
  holtrace_restore !theorems "../tests/collapse.50";
  if dest_thm (holtrace_restore_id2thm 3) <>
     ([`a:bool`],`(a:bool) = a`) then failwith "wrong contraction";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline "ORDER_REPLAY_OK";;
check_order();;
let check_truth () =
  holtrace_restore !theorems "../tests/truth.50";
  let th = holtrace_restore_id2thm 7 in
  if not (equals_thm th TRUTH && equals_thm th (holtrace_restore_name2thm "HTL_1"))
  then failwith "wrong TRUTH export";
  holtrace_restore !theorems "../tests/omitted.50";
  if dest_thm (holtrace_restore_id2thm 0) <> ([],`T = T`)
  then failwith "wrong theorem after omitted definition claim";
  holtrace_restore !theorems "../tests/conj.50";
  if dest_thm (holtrace_restore_id2thm 17) <> dest_thm AND_DEF
  then failwith "wrong conjunction definition";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline "TRUTH_REPLAY_OK";;
check_truth();;
let expected_mono = `(!x:A. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))`;;
let check_mono () =
  holtrace_restore !theorems "mono-exists.50";
  let th = holtrace_restore_name2thm "MONO_EXISTS" in
  if dest_thm th <> ([],expected_mono) ||
     dest_thm th <> dest_thm (holtrace_restore_id2thm 2723) ||
     dest_thm th <> dest_thm MONO_EXISTS then failwith "wrong MONO_EXISTS export";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline "MONO_REPLAY_OK";;
check_mono();;
let check_classical file index name goal =
  holtrace_restore !theorems file;
  let check i label t =
    if dest_thm (holtrace_restore_id2thm i) <> ([],t) ||
       dest_thm (holtrace_restore_name2thm label) <> ([],t)
    then failwith ("incorrect classical statement " ^ label) in
  check 3118 "ETA_AX" (concl ETA_AX);
  check 3193 "SELECT_AX" (concl SELECT_AX);
  check index name goal;
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline (name ^ "_REPLAY_OK");;
check_classical "excluded-middle.50" 3665 "EXCLUDED_MIDDLE" `!t. t \/ ~t`;;
check_classical "pair-exists.50" 9962 "PAIR_EXISTS_THM" `?x. ?(a:A) (b:B). x = mk_pair a b`;;
let check_prex () =
  let goal = `!P:A->bool. (?!x. P x) <=> (?x. P x /\ !y. P y ==> (y = x))` in
  holtrace_restore !theorems "exists-unique.50";
  if dest_thm (holtrace_restore_id2thm 9378) <> ([],goal) ||
     dest_thm EXISTS_UNIQUE <> ([],goal) then failwith "wrong EXISTS_UNIQUE goal";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline "EXISTS_UNIQUE_REPLAY_OK";
  holtrace_restore !theorems "ferm-pre-x.50";
  if dest_thm (holtrace_restore_id2thm 9639) <>
      ([],`(!p:bool. p ==> p) <=> (!p:bool. p ==> p)`) then failwith "wrong pre-X goal";
  if saved <> (axioms(),definitions(),types(),constants()) then failwith "changed context";
  check_axioms(); print_endline "PREX_REPLAY_OK";;
if Sys.getenv_opt "HT_REPLAY_PREX" = Some "1" then check_prex();;
holtrace_restore !theorems "prime.50"; if not (equals_thm (holtrace_restore_name2thm "ONE_OR_PRIME") ONE_OR_PRIME) then failwith "wrong statement" else (check_axioms(); print_endline "PRIME_REPLAY_OK");;
ML
grep -aE 'FLT_TARGET_OK|PROBE_TARGETS_OK|BETA_REPLAY_OK|PURE_REPLAY_OK|TRUTH_REPLAY_OK|ORDER_REPLAY_OK|MONO_REPLAY_OK|EXCLUDED_MIDDLE_REPLAY_OK|PAIR_EXISTS_THM_REPLAY_OK|PRIME_REPLAY_OK|^Exception|^Error' replay.log
for marker in FLT_TARGET_OK PROBE_TARGETS_OK BETA_REPLAY_OK PURE_REPLAY_OK TRUTH_REPLAY_OK ORDER_REPLAY_OK MONO_REPLAY_OK EXCLUDED_MIDDLE_REPLAY_OK PAIR_EXISTS_THM_REPLAY_OK PRIME_REPLAY_OK; do
    grep -aExq "(# *)?$marker" replay.log
done
if [[ ${HT_REPLAY_PREX:-0} == 1 ]]; then
    grep -aEx "(# *)?EXISTS_UNIQUE_REPLAY_OK" replay.log
    grep -aEx "(# *)?PREX_REPLAY_OK" replay.log
fi
