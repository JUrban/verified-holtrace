(* Common calling convention of a validator tail. The exported layouts
   use only concrete memory conditions. Each executable discharges this
   contract from its own instruction bytes and layout. *)
needs "../outer-proof/type_guard.ml";;

let ht_suite = new_definition
 `ht_suite tail pc stack p cap layout pool cells ends room limit <=>
    ht_link_clear pool layout (ht_iv_writes stack p cap) /\
    (!ra tys tms db k i y r ps h q.
    k < 256 /\ (k = 83 \/ k = 84 \/ ps = []) /\
    ht_saved_rule tys tms (LENGTH db) k i y ps r /\ ht_permitted db (SOME r) /\
    LENGTH db < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) tail /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ read RSI s = word 1 /\ read RBX s = FST layout /\
          ht_queued (FST layout) k i y s /\
          read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word (LENGTH db) /\
          ht_i_pairs (FST layout) p cap (SOME r) ps s /\
          ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
          ht_indexed_view (FST layout) tms s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,q) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step r db (h,q)))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_iv_writes stack p cap) s t))`;;

let HT_SUITE_NINE = prove
 (`!pc stack p cap layout pool cells ends room limit.
    ht_iv_space (pc+14) stack p cap layout pool cells ends room limit ==>
    ht_suite ht_nine_tail pc stack p cap layout pool cells ends room limit`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_suite] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_iv_space;LET_DEF;LET_END_DEF]) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_IV_NINE THEN ASM_REWRITE_TAC[]]);;

let HT_SUITE_TEN = prove
 (`!pc stack p cap layout pool cells ends room limit.
    ht_ten_space pc stack p cap layout pool cells ends room limit ==>
    ht_suite ht_ten_tail pc stack p cap layout pool cells ends room limit`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_suite] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ten_space;ht_tv_space;LET_DEF;LET_END_DEF]) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_TV_TEN THEN ASM_REWRITE_TAC[]]);;
