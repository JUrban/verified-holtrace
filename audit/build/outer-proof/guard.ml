(* The matching opcode enters a body, the other opcodes skip exactly
   its proved byte length. *)
needs "../outer-proof/conclusion.ml";;

let ht_guard = new_definition
 `ht_guard code k len <=>
    !pc ctx op. ensures x86
     (\s. bytes_loaded s (word pc) code /\ read RIP s = word pc /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op)
     (\s. read RIP s = word(pc + (if op = word k then LENGTH code else LENGTH code + len)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_guard_tac mc tag =
  REWRITE_TAC[ht_guard;SOME_FLAGS;fst mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC mc [1] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC (mk_eq(`op:int64`,mk_comb(`word:num->int64`,mk_small_numeral tag))) THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC mc [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let HT_GUARD_ENTER = prove
 (`!code k len. ht_guard code k len ==> ht_skip_validator code k`,
  REWRITE_TAC[ht_guard;ht_skip_validator] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word k:int64`] th)) THEN REWRITE_TAC[]);;

let HT_GUARD_SKIP = prove
 (`!code k len body t. ht_guard code k len /\ LENGTH body = len /\
    ~(word t:int64 = word k) ==> ht_skip_validator (APPEND code body) t`,
  REWRITE_TAC[ht_guard;ht_skip_validator;LENGTH_APPEND;bytes_loaded_append] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jump") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN REMOVE_THEN "jump" (MP_TAC o SPECL [`pc:num`;`ctx:int64`;`word t:int64`]) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(LABEL_TAC "run") THEN GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "run" (MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]);;

let HT_SETS_LENGTH = prove
 (`LENGTH ht_sets_mc = 381`,
  REWRITE_TAC[ht_sets_mc;LENGTH_APPEND;fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;
    fst HT_SETPAIR_EXEC;fst HT_WEAVE_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_GUARD_BINARY = prove
 (`!guard body k len. ht_guard guard k len /\ ht_binary_tag k /\ ht_conclusion_check body k
    ==> ht_cached_validator
      (APPEND guard (APPEND (APPEND ht_triple_mc body) ht_sets_mc)) k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_CACHED_SKIP THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_GUARD_ENTER];MATCH_MP_TAC HT_BINARY_VALIDATOR THEN
    ASM_SIMP_TAC[HT_TRIPLE_HEAD]]);;
