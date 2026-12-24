(* The record call lands here. EOF still uses the original dispatcher. *)
needs "../outer-proof/slash_run.ml";;
needs "../outer-proof/ten_code.ml";;

let ht_exportgate_mc = define_assert_from_elf "ht_exportgate_mc" "../exportgate.o"
 ([0x48;0x83;0xfa;0x2f;0x0f;0x85;0xd0;0xc7;0xff;0xff]);;

let HT_EXPORTGATE_EXEC = X86_MK_EXEC_RULE ht_exportgate_mc;;

let HT_EXPORT_JUMP = prove
 (`!pc k. k < 256 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_exportgate_mc /\
          read RIP s = word pc /\ read RDX s = word k)
     (\s. read RIP s = (if k = 47 then word(pc+10) else word_sub (word pc) (word 14374)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EXPORTGATE_EXEC [1] THEN
  SUBGOAL_THEN `val(word k:int64) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word k) (word 47):int64) = 0 <=> k = 47`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `k = 47` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_EXPORTGATE_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`] THEN CONV_TAC WORD_REDUCE_CONV);;
let HT_EXPORT_GATE =
  GEN `pc:num` (REWRITE_RULE[ARITH_RULE `(pc+14603)+10=pc+14613`;
    prove(`word_sub (word(pc+14603)) (word 14374):int64 = word(pc+229)`,
      REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`;
                  GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV)]
    (SPEC `pc+14603` HT_EXPORT_JUMP));;

let HT_EXPORT_REGULAR = prove
 (`!a pc stack ctx c xs rest s t.
    ht_export_route a pc stack ctx (SOME(c,xs,rest)) s /\
    ht_at_branch s t /\ read RIP t = word(pc+229) ==>
    ht_drive_route a pc stack ctx (SOME(c,xs,rest)) t`,
  REWRITE_TAC[ht_export_route;ht_export_call;ht_at_branch;ht_drive_route;ht_drive_call;
    FST;SND;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_exports_of = new_definition
 `ht_exports_of (tys:type list,tms:term list,db:(term list#term)list,
                 ns:(num list)list,pending:ht_rule option) = ns`;;

let HT_EXPORT_UNCHANGED = prove
 (`!st st' k args. ~(k = 47) /\
    ht_set_advance (CONS k args) st = SOME st' ==>
    ht_exports_of st' = ht_exports_of st`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_exports_of] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `~(ht_kind (CONS k args) = 4)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_kind;HD] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]);ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ] THEN MESON_TAC[]);;
