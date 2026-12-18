(* Validate the widths of both 31-bit identifiers and the 2-bit tag.
   Argument seven is on the stack, after the return address. *)
needs "../../proof/bind.ml";;

let ht_node_mc = define_assert_from_elf "ht_node_mc" "../node.o"
 ([0x49;0x83;0xf8;0x04;0x73;0x73;0xb8;0x00;0x00;0x00;0x80;0x49;
   0x39;0xc1;0x73;0x69;0x4c;0x8b;0x54;0x24;0x08;0x49;0x39;0xc2;
   0x73;0x5f;0x49;0xc1;0xe0;0x3e;0x49;0xc1;0xe1;0x1f;0x4d;0x01;
   0xc1;0x49;0x89;0xc8;0x4b;0x8d;0x0c;0x11]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc)))
  @ [0x31;0xc0;0xc3]);;

let HT_NODE_EXEC = X86_MK_EXEC_RULE ht_node_mc;;

let HT_NODE_WIDE = prove
 (`!base count cap tbl tag a b pc stack ra.
    ~(val tag < 4 /\ val a < 2 EXP 31 /\ val b < 2 EXP 31)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_node_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = b /\
           C_ARGUMENTS [base;count;cap;tbl;tag;a] s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = word 0)
      (MAYCHANGE [RIP;RSP;RAX;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_NODE_EXEC [1;2] THEN
  ASM_CASES_TAC `4 <= val(tag:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_NODE_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [3;4;5] THEN
  ASM_CASES_TAC `2147483648 <= val(a:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_NODE_EXEC [6;7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [6;7;8] THEN
  SUBGOAL_THEN `2147483648 <= val(b:int64)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [9;10] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NODE_SUBROUTINE = prove
 (`!ks tag a b base cap tbl pc stack ra.
    tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    LENGTH ks <= cap /\ cap <= 2 EXP 60 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_node_mc);(stack,16)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_node_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word b /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;tbl;word tag;word a] s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result (ht_hash cap) ks base tbl (2 EXP 24)
             (ht_intern (ht_hash cap) cap ks (ht_pack tag a b)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap (ht_pack tag a b))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_NODE_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[HT_STORAGE;ht_heads] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_NODE_EXEC [1;2] THEN
  SUBGOAL_THEN `~(4 <= val(word tag:int64))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `x < 4 ==> x < 2 EXP 64`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [3;4;5] THEN
  SUBGOAL_THEN `~(2147483648 <= val(word a:int64))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `x < 2 EXP 31 ==> x < 2 EXP 64`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [6;7;8] THEN
  SUBGOAL_THEN `~(2147483648 <= val(word b:int64))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `x < 2 EXP 31 ==> x < 2 EXP 64`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_NODE_EXEC [9;10;11;12;13] THEN
  SUBGOAL_THEN
   `word_add (word_add (word_shl (word a) 31) (word_shl (word tag) 62))
             (word (1 * val(word b:int64))):int64 = ht_pack tag a b`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_SHL_WORD;MULT_CLAUSES;WORD_VAL;GSYM WORD_ADD;ht_pack] THEN
    AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack tag a b`] HT_HASH_BOUND) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_node_mc,HT_NODE_EXEC,44,ht_bind_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_BIND_SUBROUTINE)
   [`ks:int64 list`;`ht_pack tag a b`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc + 44`;`stack:int64`;`ra:int64`] 14 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NODE_DAG = prove
 (`!names types nodes t ks tag a b base cap tbl pc stack ra.
    ht_dag names types nodes ks /\ ht_shape names types nodes t tag a b /\ ht_wt t /\
    tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_node_mc);(stack,16)]
                              [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_node_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word b /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;tbl;word tag;word a] s /\
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM (ht_pack tag a b) ks /\ LENGTH ks = cap /\ ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks s
     else
       ?ks' nodes'. ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks' s /\
             ht_dag names types nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM (ht_pack tag a b) ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap (ht_pack tag a b))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 24) (ht_intern (ht_hash cap) cap ks (ht_pack tag a b)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_DAG_INTERN_POST) THEN
    ASM_REWRITE_TAC[ht_key] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_NODE_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
