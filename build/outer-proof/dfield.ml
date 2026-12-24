(* Scan an arbitrary byte string up to and including the first closing
   bracket. A missing delimiter or empty field returns zero. *)
needs "../outer-proof/bcontract.ml";;

let ht_dfield_mc = define_assert_from_elf "ht_dfield_mc" "../dfield.o"
  [0x31;0xc0;0x48;0x85;0xf6;0x74;0x15;0x4c;0x0f;0xb6;0x17;0x48;
   0xff;0xc7;0x48;0xff;0xce;0x49;0x83;0xfa;0x5d;0x74;0x07;0x48;
   0xff;0xc0;0xeb;0xe6;0x31;0xc0;0xc3];;

let HT_DFIELD_EXEC = X86_MK_EXEC_RULE ht_dfield_mc;;

let ht_df_changes = new_definition
 `ht_df_changes =
    MAYCHANGE [RIP;RSP;RDI;RSI;RAX;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_df_saved = new_definition
 `ht_df_saved s t <=>
    read memory t = read memory s /\ read RBX t = read RBX s /\
    read RBP t = read RBP s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read RDX t = read RDX s /\ read RCX t = read RCX s /\ read R8 t = read R8 s /\
    read R9 t = read R9 s`;;

let HT_DF_SAVED = prove
 (`!s t. ht_df_changes s t ==> ht_df_saved s t`,
  REWRITE_TAC[ht_df_changes;ht_df_saved] THEN HT_READ_FRAME_TAC);;

let HT_DF_START = prove
 (`!pc stack a n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dfield_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RDI s = a /\ read RSI s = n)
     (\s. read RIP s = word(pc+2) /\ read RSP s = stack /\
          read RDI s = a /\ read RSI s = n /\ read RAX s = word 0)
     ht_df_changes`,
  REWRITE_TAC[ht_df_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_DFIELD_EXEC [1]);;

let HT_DF_EMPTY = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dfield_mc /\ read RIP s = word(pc+2) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RSI s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_df_changes`,
  REWRITE_TAC[ht_df_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_DFIELD_EXEC [1;2;3;4]);;

let HT_DF_IS_END = prove
 (`!b:byte. val(word_sub (word_zx b) (word 93):int64) = 0 <=> b = word 93`,
  SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH;GSYM VAL_EQ;
           WORD_REDUCE_CONV `val(word 93:int64)`;WORD_REDUCE_CONV `val(word 93:byte)`]);;

let ht_df_step_spec =
 `!pc stack ra a b n m. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dfield_mc /\ read RIP s = word(pc+2) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(SUC n) /\ read RAX s = word m /\
          read (memory :> bytes8 a) s = b)
     (\s. read RDI s = word_add a (word 1) /\ read RSI s = word n /\
          (if b = word 93 then
            read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word m
           else read RIP s = word(pc+2) /\ read RSP s = stack /\ read RAX s = word(SUC m)))
     ht_df_changes`;;

let HT_DF_STEP = prove
 (ht_df_step_spec,
  REWRITE_TAC[ht_df_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DFIELD_EXEC (1--6) THEN
  ASM_CASES_TAC `b:byte = word 93` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[HT_DF_IS_END;th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_DFIELD_EXEC [7;8] THENL [ALL_TAC;X86_STEPS_TAC HT_DFIELD_EXEC [9]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let ht_df_out = new_definition
 `ht_df_out a xs m stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?bs zs.
      xs = APPEND bs (CONS (word 93:byte) zs) /\ ALL (\c. ~(c = word 93)) bs /\
      read RAX s = word(m + LENGTH bs) /\
      read RDI s = word_add a (word(SUC(LENGTH bs))) /\ read RSI s = word(LENGTH zs))`;;

let ht_df_loop_spec =
 `!xs pc a m stack ra. LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dfield_mc /\ read RIP s = word(pc+2) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(LENGTH xs) /\ read RAX s = word m /\ ht_input s a xs)
     (ht_df_out a xs m stack ra) ht_df_saved`;;

let ht_df_mem_tac =
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];;

let ht_df_end_tac =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_df_out;ht_df_saved];;

let HT_DF_LOOP = prove
 (ht_df_loop_spec,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ensures;LENGTH;HT_INPUT_CONS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_DF_EMPTY) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_df_saved] o MATCH_MP HT_DF_SAVED)) THEN ht_df_end_tac;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`h:byte`;`LENGTH(t:byte list)`;`m:num`]
    HT_DF_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_df_saved] o MATCH_MP HT_DF_SAVED)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ht_df_end_tac THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`[]:byte list`;`t:byte list`] THEN
    ASM_REWRITE_TAC[APPEND;ALL;LENGTH;ADD_CLAUSES;ARITH];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`;`word_add a (word 1):int64`;`SUC m`;`stack:int64`;`ra:int64`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ht_df_mem_tac;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_df_out;ht_df_saved] THEN STRIP_TAC THEN
  ht_df_end_tac THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (h:byte) bs`;`zs:byte list`] THEN
  ASM_REWRITE_TAC[APPEND;ALL;LENGTH;ADD_CLAUSES;WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC WORD_RULE);;

let HT_DFIELD_MACHINE = prove
 (`!xs pc a stack ra. LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dfield_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs)
     (ht_df_out a xs 0 stack ra) ht_df_saved`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`word(LENGTH(xs:byte list)):int64`] HT_DF_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_df_saved] o MATCH_MP HT_DF_SAVED)) THEN
  MP_TAC(SPECL [`xs:byte list`;`pc:num`;`a:int64`;`0`;`stack:int64`;`ra:int64`] HT_DF_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ht_df_mem_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_df_saved] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_df_saved]);;
