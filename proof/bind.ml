(* Combine capacity-masked bucket selection with collision-checked interning. *)
needs "../../proof/dag.ml";;

let ht_bind_mc = define_assert_from_elf "ht_bind_mc" "../bind.o"
 ([0x48;0x69;0xc1;0x47;0x86;0xc8;0x61;0x48;0xc1;0xe8;0x20;
   0x25;0xff;0xff;0xff;0x00;0x21;0xd0;0x4d;0x8d;0x04;0xc0]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fast_mc))));;

let HT_BIND_EXEC = X86_MK_EXEC_RULE ht_bind_mc;;

let ht_hash = new_definition
 `ht_hash cap (k:int64) =
    val(word_and (word_and (word_ushr (word_mul k (word 0x61c88647)) 32)
                           (word 16777215)) (word cap))`;;

let HT_HASH_BOUND = prove
 (`!cap k. ht_hash cap k < 2 EXP 24`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_hash] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `val(word_and
    (word_ushr (word_mul k (word 0x61c88647)) 32) (word 16777215):int64)` THEN
  REWRITE_TAC[VAL_WORD_AND_LE] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `16777215` THEN
  REWRITE_TAC[VAL_WORD_AND_WORD_LE] THEN ARITH_TAC);;

let HT_HASH_ZX = prove
 (`!w:int64 c:int64. word_zx
    (word_and
      (word_zx (word_zx (word_and (word_zx w) (word 16777215):int32):int64))
      (word_zx c):int32):int64 =
    word_and (word_and w (word 16777215)) c`,
  CONV_TAC WORD_BLAST);;

let HT_BIND_GENERAL = prove
 (`!hash ks k base cap tbl pc stack ra.
    ht_hash cap k = hash k /\ LENGTH ks <= cap /\ cap <= 2 EXP 60 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bind_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_bind_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl] s /\
           ht_storage hash ks base s /\ ht_heads hash ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result hash ks base tbl (2 EXP 24) (ht_intern hash cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_BIND_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cap:num`;`k:int64`] HT_HASH_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[HT_STORAGE;ht_heads] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIND_EXEC [1;2;3;4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_HASH_ZX;GSYM ht_hash;
    ASSUME `ht_hash cap k = (hash:int64->num) k`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bind_mc,HT_BIND_EXEC,22,ht_fast_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_FAST_SUBROUTINE)
   [`hash:int64->num`;`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;
    `tbl:int64`;`2 EXP 24`;`pc + 22`;`stack:int64`;`ra:int64`] 6 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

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
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result (ht_hash cap) ks base tbl (2 EXP 24) (ht_intern (ht_hash cap) cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REPEAT GEN_TAC THEN MP_TAC (SPECL [`ht_hash cap`;`ks:int64 list`;`k:int64`;
    `base:int64`;`cap:num`;`tbl:int64`;`pc:num`;`stack:int64`;`ra:int64`] HT_BIND_GENERAL) THEN
  REWRITE_TAC[]);;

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
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_contract (ht_hash cap) cap base tbl (2 EXP 24) ks k s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 24) (ht_intern (ht_hash cap) cap ks k) s` THEN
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
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s
     else
       ?ks' nodes'. ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks' s /\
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
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 24) (ht_intern (ht_hash cap) cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_DAG_INTERN_POST) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIND_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
