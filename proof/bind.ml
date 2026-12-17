(* Combine fixed-size bucket selection with collision-checked interning. *)
needs "../../proof/dag.ml";;

let ht_bind_mc = define_assert_from_elf "ht_bind_mc" "../bind.o"
 ([0x48;0xb8;0x15;0x7c;0x4a;0x7f;0xb9;0x79;0x37;0x9e;0x48;0x0f;
   0xaf;0xc1;0x48;0xc1;0xe8;0x28;0x4d;0x8d;0x04;0xc0]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fast_mc))));;

let HT_BIND_EXEC = X86_MK_EXEC_RULE ht_bind_mc;;

let ht_hash = new_definition
 `ht_hash (k:int64) = val(word_ushr (word_mul (word 0x9e3779b97f4a7c15) k) 40)`;;

let HT_HASH_BOUND = prove
 (`!k. ht_hash k < 2 EXP 24`,
  REWRITE_TAC[ht_hash;VAL_WORD_USHR;RDIV_LT_EQ;EXP_EQ_0] THEN
  GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `word_mul (word 0x9e3779b97f4a7c15) k:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let HT_BIND_SUBROUTINE = prove
 (`!ks k base cap tbl pc stack ra.
    LENGTH ks <= cap /\ cap <= 2 EXP 60 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_storage ht_hash ks base s /\ ht_heads ht_hash ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result ht_hash ks base tbl (2 EXP 24) (ht_intern ht_hash cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_BIND_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `k:int64` HT_HASH_BOUND) THEN
  REWRITE_TAC[HT_STORAGE;ht_heads] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIND_EXEC [1;2;3;4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ht_hash]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bind_mc,HT_BIND_EXEC,22,ht_fast_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_FAST_SUBROUTINE)
   [`ht_hash:int64->num`;`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;
    `tbl:int64`;`2 EXP 24`;`pc + 22`;`stack:int64`;`ra:int64`] 5 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_BIND_CONTRACT = prove
 (`!ks k base cap tbl pc stack ra.
    cap <= 2 EXP 60 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_dictionary ht_hash cap base tbl (2 EXP 24) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_contract ht_hash cap base tbl (2 EXP 24) ks k s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result ht_hash ks base tbl (2 EXP 24) (ht_intern ht_hash cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIND_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;

let HT_BIND_DAG = prove
 (`!names types nodes t ks k base cap tbl pc stack ra.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_dictionary ht_hash cap base tbl (2 EXP 24) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary ht_hash cap base tbl (2 EXP 24) ks s
     else
       ?ks' nodes'. ht_dictionary ht_hash cap base tbl (2 EXP 24) ks' s /\
             ht_dag names types nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result ht_hash ks base tbl (2 EXP 24) (ht_intern ht_hash cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_DAG_INTERN_POST) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIND_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
