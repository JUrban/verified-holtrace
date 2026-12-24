(* Combine capacity-masked bucket selection with collision-checked interning. *)
needs "../../proof/dag.ml";;

needs "../../proof/compact.ml";;

let HT_BIND_CONTRACT = prove
 (`!ks k base cap tbl pc stack ra.
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_contract (ht_hash cap) cap base tbl (2 EXP 28) ks k s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28) (ht_intern (ht_hash cap) cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC HT_BIND_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;

let HT_BIND_DAG = prove
 (`!names types nodes t ks k base cap tbl pc stack ra.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s
     else
       ?ks' nodes'. ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s /\
             ht_dag names types nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28) (ht_intern (ht_hash cap) cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_DAG_INTERN_POST) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIND_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
