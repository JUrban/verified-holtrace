(* The dispatch code at drive + 191 ends at the ordinary dispatcher.
   The comparison that selects e clears carry. The unsigned branch
   that selects an ordinary t requires carry. *)
needs "../../proof/typed_state.ml";;
needs "../../proof/outer_opcode.ml";;

needs "../../proof/late_bytes.ml";;

let HT_LATE_EXEC = X86_MK_EXEC_RULE ht_late_mc;;

let ht_late_hit = new_definition
 `ht_late_hit k fresh <=> k = 101 \/ k = 116 /\ fresh:int64 = word 0`;;

let ht_late_at = new_definition
 `ht_late_at pc k fresh s <=>
    if ht_late_hit k fresh then read RIP s = word(pc+216) /\ (read CF s <=> k = 116)
    else read RIP s = word(pc+18763)`;;

let ht_late_select = new_definition
 `ht_late_select pc k fresh :int64 =
    if ht_late_hit k fresh then word(pc+(if k = 116 then 5990 else 229))
    else ht_outer_select (pc+15185) k (~(fresh = word 0))`;;

let ht_late_probe_spec =
 `!pc ctx k fresh. k < 256 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_late_mc /\ read RIP s = word pc /\
          read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh)
     (\s. if ht_late_hit k fresh then read RIP s = word(pc+25) /\ (read CF s <=> k = 116)
          else read RIP s = word(pc+25546))
     ht_tg_step`;;

let HT_LATE_TEST = prove
 (`!k n. k < 256 /\ n < 256 ==>
    (val (word_sub (word_zx (word k:int64)) (word n):int32) = 0 <=> k = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`;
    ARITH_RULE `k < 256 ==> k < 2 EXP 32`]);;

let HT_LATE_PROBE = prove
 (ht_late_probe_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tg_step;SOME_FLAGS] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_LATE_EXEC [1] THEN
  let branch n v =
    let tag = mk_small_numeral v in
    let eq = MATCH_MP (SPECL [`k:num`;tag] HT_LATE_TEST)
      (CONJ (ASSUME `k < 256`) (EQT_ELIM(NUM_REDUCE_CONV (mk_comb(mk_comb(`(<)`,tag),`256`))))) in
    RULE_ASSUM_TAC (REWRITE_RULE[eq]) THEN ASM_CASES_TAC (mk_eq(`k:num`,tag)) THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_LATE_EXEC [n] in
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_late_hit;ARITH] THEN
    TRY MONOTONE_MAYCHANGE_TAC in
  branch 2 101 THENL
   [done_tac THEN CONV_TAC WORD_REDUCE_CONV THEN INT_ARITH_TAC;
    X86_STEPS_TAC HT_LATE_EXEC [3]] THEN
  branch 4 116 THENL
   [X86_STEPS_TAC HT_LATE_EXEC [5;6] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_1;ARITH_RULE `v < 1 <=> v = 0`;VAL_EQ_0]) THEN
    ASM_CASES_TAC `fresh:int64 = word 0` THEN
    FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THENL
     [done_tac; X86_STEPS_TAC HT_LATE_EXEC [7] THEN done_tac];
    X86_STEPS_TAC HT_LATE_EXEC [5] THEN done_tac]);;

let HT_LATE_STORE = prove
 (`!pc ctx k fresh.
    nonoverlapping (word pc,38) (word_add ctx (word 400),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_late_mc /\ read RIP s = word(pc+25) /\
          read RBX s = ctx /\ read RDX s = word k /\ (read CF s <=> k = 116) /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh)
     (\s. read RIP s = word(pc+(if k = 116 then 5799 else 38)) /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh)
     (ht_outer_writes ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_writes;SOME_FLAGS] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_LATE_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_LATE_SLOW = prove
 (`!pc k fresh s.
    ht_late_at pc k fresh s ==>
    (~(k = 101) /\ (k = 116 ==> ~(fresh = word 0)) ==> read RIP s = word(pc+18763))`,
  REWRITE_TAC[ht_late_at;ht_late_hit] THEN MESON_TAC[]);;
