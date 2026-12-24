(* The exact instruction table shared with the native runtime. The image
   predicate specifies each entry, with no external procedure assumptions. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/binder_rules.ml";;

let RQ_ENTRY,RQ_HALT =
  let src = rq_discover_with ht_reader_rules `ht_binder_requests gs files` in
  let code,procs = rq_assemble src in
  if Array.length code <> 9318 || fst procs.(0) <> 6 ||
     rq_text code <> string_of_file "../../src/intro_general.inc"
  then failwith "rq_program: instruction table mismatch";
  let _,_,a,b = rq_all_proofs src code procs in a,b;;

let RQ_PROGRAM = prove
 (`!c n gs files z.
     rq_image c /\
     rq_runs c n 6 [RQAtom 0;rq_list RQAtom gs;rq_list (rq_list RQAtom) files;RQAtom 0] z
     ==> z = rq_option RQAtom (ht_binder_requests gs files)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  let entry = MATCH_MP (SPEC `c:num->num#num#num` RQ_ENTRY) (ASSUME `rq_image c`) in
  MP_TAC (SPECL [`0`;`[RQAtom 0]`] (REWRITE_RULE[rq_proc]
    (SPECL [`n:num`;`gs:num list`;`files:(num list)list`] entry))) THEN
  REWRITE_TAC[rq_flow;APPEND] THEN
  DISCH_THEN (MP_TAC o SPECL [`n:num`;`z:rq_data`]) THEN REWRITE_TAC[LE_REFL] THEN
  ASM_MESON_TAC[RQ_STOP;RQ_HALT]);;
