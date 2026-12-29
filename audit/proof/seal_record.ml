(* Frame facts for each write preserve the stack that is not growing. *)
needs "../../proof/seal_state.ml";;

let ht_seal_extend_tac upper =
  let held = if upper then `marks:ht_seal_job list` else `todo:ht_seal_job list` in
  let bound = if upper then HT_SEAL_ADD_KEEP else HT_SEAL_PUSH_KEEP in
  REWRITE_TAC[ht_seal_state;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let th = SPECL [`stack:int64`;mk_comb(`LENGTH:ht_seal_job list->num`,held);
                   `s:x86state`;`t:x86state`] bound in
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC HT_SEAL_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC HT_SEAL_PUSH THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`k:int64`;`i:int64`] THEN
           ASM_REWRITE_TAC[];
         MATCH_MP_TAC HT_SEAL_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
           MATCH_MP_TAC HT_POLY_WEAK THEN ASM_REWRITE_TAC[];
         ASM_ARITH_TAC];;

let HT_SEAL_RECORD_PUSH = prove
 (`!pc stack nb tb mb names types nodes marks todo s t k i j.
    ht_seal_state pc stack nb tb mb names types nodes marks todo s /\ LENGTH todo < 196608 /\
    ht_seal_write (ht_cell (ht_visit_area stack) (LENGTH todo)) 8 R14 s t /\
    read R14 t = word(SUC(LENGTH todo)) /\
    read (memory :> bytes64 (ht_cell (ht_visit_area stack) (LENGTH todo))) t =
      ht_seal_word k i /\ val k < 2 EXP 32 /\ val i < 2 EXP 32 /\ ht_seal_ref types nodes k i j
    ==> ht_seal_state pc stack nb tb mb names types nodes marks (CONS j todo) t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  ht_seal_extend_tac false);;

let HT_SEAL_RECORD_ADD = prove
 (`!pc stack nb tb mb names types nodes marks todo s t k i j.
    ht_seal_state pc stack nb tb mb names types nodes marks todo s /\ LENGTH marks < 196608 /\
    ht_seal_write (ht_cell (ht_poly_area stack) (LENGTH marks)) 8 RCX s t /\
    read RCX t = word(SUC(LENGTH marks)) /\
    read (memory :> bytes64 (ht_cell (ht_poly_area stack) (LENGTH marks))) t =
      ht_seal_word k i /\ val k < 2 EXP 32 /\ val i < 2 EXP 32 /\ ht_seal_ref types nodes k i j
    ==> ht_seal_state pc stack nb tb mb names types nodes (CONS j marks) todo t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  ht_seal_extend_tac true);;

let HT_SEAL_RECORD_SCOPE = prove
 (`!pc stack nb tb mb names types nodes marks todo s t i j v b.
    ht_seal_state pc stack nb tb mb names types nodes marks todo s /\ LENGTH todo < 196607 /\
    ht_seal_write (ht_cell (ht_visit_area stack) (LENGTH todo)) 16 R14 s t /\
    read R14 t = word(SUC(SUC(LENGTH todo))) /\
    read (memory :> bytes64 (ht_cell (ht_visit_area stack) (LENGTH todo))) t =
      ht_seal_word (word 3) i /\
    read (memory :> bytes64 (ht_cell (ht_visit_area stack) (SUC(LENGTH todo)))) t =
      ht_seal_word (word 0) j /\
    val i < 2 EXP 32 /\ val j < 2 EXP 32 /\ nodes (val i) v /\ nodes (val j) b
    ==> ht_seal_state pc stack nb tb mb names types nodes marks
          (CONS (HInspect b) (CONS (HScope v) todo)) t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  REWRITE_TAC[ht_seal_state;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`LENGTH(todo:ht_seal_job list)`;`s:x86state`;`t:x86state`]
    HT_SEAL_TWO_KEEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_SEAL_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC;
    MATCH_MP_TAC HT_SEAL_PUSH THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`word 0:int64`;`j:int64`] THEN
    ASM_REWRITE_TAC[ht_seal_ref;LENGTH;VAL_WORD_0;ARITH_RULE `0 < 2 EXP 32`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_SEAL_PUSH THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`word 3:int64`;`i:int64`] THEN
      ASM_REWRITE_TAC[ht_seal_ref;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[ht_poly_unchanged]];
    MATCH_MP_TAC HT_SEAL_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_POLY_WEAK THEN ASM_REWRITE_TAC[]]);;
