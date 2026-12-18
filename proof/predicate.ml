(* Verify the inner predicate type for both primitive constants. *)
needs "../../proof/unfun.ml";;
needs "../../proof/pair.ml";;

let ht_predicate_mc = define_assert_from_elf "ht_predicate_mc" "../predicate.o"
 ([0xe8;0x1a;0x00;0x00;0x00;0x48;0x39;0xd0;0x75;0x12;0x48;0x8d;
   0x44;0x09;0xfe;0x48;0x83;0x3c;0xc7;0x00;0x75;0x06;0xb8;0x01;
   0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_unfun_mc))));;

let HT_PREDICATE_EXEC = X86_MK_EXEC_RULE ht_predicate_mc;;

let HT_BOOL_READ = prove
 (`!names types ks f ft base s.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    types f ft /\ ht_key_reads ks base s
    ==> (read (memory :> bytes64 (word_add base (word(16*(f-1))))) s =
         word 0 <=> ft = Bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_tykey names types (word 0) Bool` ASSUME_TAC THENL
   [REWRITE_TAC[ht_tykey] THEN MAP_EVERY EXISTS_TAC [`0`;`0`;`0`] THEN
    REWRITE_TAC[ht_tyshape;ht_pack] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
        `f:num`;`ft:type`;`base:int64`;`s:x86state`] HT_TYPE_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_codes (types:num->type->bool) /\ ht_codec (ht_tykey names)` MP_TAC THENL
   [ASM_MESON_TAC[ht_graph;HT_TY_CODEC];ALL_TAC] THEN
  REWRITE_TAC[ht_codec] THEN ASM_MESON_TAC[]);;

let HT_ID_WORD = prove
 (`!a. 0 < a /\ a < 2 EXP 31 ==>
    val(word a:int64) = a /\ ~(word a:int64 = word 0)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `val(word a:int64) = 0` MP_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0];
      SUBGOAL_THEN `a < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC]]);;

let ht_predicate_spec =
 `!names types ks f ft d dt base pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    types f ft /\ types d dt /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,LENGTH ht_predicate_mc);(base,16*LENGTH ks)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_predicate_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word f;word d] s /\ ht_key_reads ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = if ft = Fun dt Bool then word 1 else word 0)
      (MAYCHANGE [RIP;RSP;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`;;

let HT_PREDICATE = prove
 (ht_predicate_spec,
  REWRITE_TAC[ALL;fst HT_PREDICATE_EXEC;C_ARGUMENTS;SOME_FLAGS;HT_STORAGE;ht_key_reads] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < d /\ d < 2 EXP 31` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ID_WORD) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PREDICATE_EXEC [1] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_predicate_mc,HT_PREDICATE_EXEC,31,ht_unfun_mc,REWRITE_RULE[HT_STORAGE;ht_key_reads] HT_UNFUN)
   [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;`f:num`;
    `ft:type`;`base:int64`;`pc + 31`;`word_sub stack (word 8):int64`;`word(pc+5):int64`] 2 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_unfun_result types ft s2` THEN REWRITE_TAC[ht_unfun_result] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:type`
     (X_CHOOSE_THEN `v:type` STRIP_ASSUME_TAC))))) THENL
   [SUBGOAL_THEN `~(ft = Fun dt Bool)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    X86_STEPS_TAC HT_PREDICATE_EXEC [3] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_WORD_0;ASSUME `val(word d:int64) = d`]) THEN
    SUBGOAL_THEN `~(0 = d)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_PREDICATE_EXEC [4;5;6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i:num = d <=> (u:type) = dt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ht_tykey names`;`types:num->type->bool`;`ks:int64 list`;`i:num`;
        `d:num`;`u:type`;`dt:type`] HT_GRAPH_EQUALITY) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [MP_TAC(SPEC `i:num` HT_ID_WORD) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_PREDICATE_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;ASSUME `val(word d:int64) = d`;
                 ASSUME `val(word i:int64) = i`;ASSUME `i:num = d <=> (u:type) = dt`]) THEN
  ASM_CASES_TAC `u:type = dt` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;X86_STEPS_TAC HT_PREDICATE_EXEC [4;5;6] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[type_INJ]] THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `l < 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_PREDICATE_EXEC [4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_PAIR_OFFSET (ASSUME `l < 2 EXP 60`)]) THEN
  STRIP_ASSUME_TAC (MATCH_MP HT_PAIR_OFFSET (ASSUME `l < 2 EXP 60`)) THEN
  X86_VSTEPS_TAC HT_PREDICATE_EXEC [6] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
        `SUC l`;`v:type`;`base:int64`;`s5:x86state`] HT_BOOL_READ) THEN
  ASM_REWRITE_TAC[HT_STORAGE;ht_key_reads;SUC_SUB1] THEN
  DISCH_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;th])) THEN
  DISCARD_OLDSTATE_TAC "s6" THEN
  ASM_CASES_TAC `v = Bool` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_PREDICATE_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[type_INJ]);;
