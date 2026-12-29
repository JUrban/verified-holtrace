(* This image uses a prefix of the 9,467-row table. Nothing relies on
   the values in padding rows. The executable fills them with zeros. *)
needs "../../proof/scale_rules.ml";;
needs "../../proof/rq_io.ml";;

let HT_SCALE_ENTRY,HT_SCALE_HALT =
  let src = rq_discover_with ht_scale_rules `ht_scale_gate gs files` in
  let code,procs = rq_assemble src in
  if Array.length code <> 8538 || fst procs.(0) <> 6 ||
     rq_text code <> string_of_file "../../src/scale.inc"
  then failwith "scale_program: instruction table mismatch";
  let _,_,a,b = rq_prove_image "ht_scale" src code procs in a,b;;

let HT_SCALE_PROGRAM = prove
 (`!c n gs files z.
     ht_scale_image c /\
     rq_runs c n 6 [RQAtom 0;rq_list RQAtom gs;rq_list (rq_list RQAtom) files;RQAtom 0] z
     ==> z = rq_option RQAtom (ht_scale_gate gs files)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  let entry = MATCH_MP (SPEC `c:num->num#num#num` HT_SCALE_ENTRY) (ASSUME `ht_scale_image c`) in
  MP_TAC (SPECL [`0`;`[RQAtom 0]`] (REWRITE_RULE[rq_proc]
    (SPECL [`n:num`;`gs:num list`;`files:(num list)list`] entry))) THEN
  REWRITE_TAC[rq_flow;APPEND] THEN
  DISCH_THEN (MP_TAC o SPECL [`n:num`;`z:rq_data`]) THEN REWRITE_TAC[LE_REFL] THEN
  ASM_MESON_TAC[RQ_STOP;HT_SCALE_HALT]);;

let HT_SCALE_ACCEPT = prove
 (`!c n gs files a b. ht_scale_image c /\
    rq_runs c n 6 (rq_initial gs files) (RQPair (RQAtom a) b)
    ==> ht_scale_gate (MAP val gs) (MAP (MAP val) files) = SOME a`,
  REWRITE_TAC[rq_initial;RQ_BYTES_IMAGE;RQ_FILES_IMAGE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_SCALE_PROGRAM) THEN
  SPEC_TAC (`ht_scale_gate (MAP val (gs:byte list))
               (MAP (MAP val) (files:(byte list)list))`,`r:num option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[rq_option;RQ_DATA_DISTINCT;RQ_DATA_INJ;option_INJ] THEN MESON_TAC[]);;

let HT_SCALE_FRONT = prove
 (`!pc r l d t f n gs files.
    ensures x86
      (\s. rq_native_entry pc r l d t f n gs files s /\
           ht_scale_image (rq_decode_row (word t) (read memory s)))
      (\s. read RAX s = word 0 \/
           ?a. val(read RAX s) = a+1 /\
               ht_scale_gate (MAP val gs) (MAP (MAP val) files) = SOME a)
      (rq_restored r l d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`r:num`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;
      `gs:byte list`;`files:(byte list)list`;`rq_decode_row (word t) (read memory s)`;
      `s:x86state`;
      `\v:int64. v = word 0 \/ ?a. val v = a+1 /\
               ht_scale_gate (MAP val (gs:byte list)) (MAP (MAP val) (files:(byte list)list)) =
               SOME a`] RQ_NATIVE_CALL) THEN
  ASM_REWRITE_TAC[RQ_DECODE_TABLE] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN EXISTS_TAC `a:num` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RQ_VAL THEN ASM_ARITH_TAC;
    MATCH_MP_TAC HT_SCALE_ACCEPT THEN MAP_EVERY EXISTS_TAC
      [`rq_decode_row (word t) (read memory s)`;`n:num`;`b:rq_data`] THEN
    ASM_REWRITE_TAC[]]);;
