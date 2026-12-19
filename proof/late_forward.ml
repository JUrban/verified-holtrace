(* The slow path is the original typed dispatcher. On a hit, write
   only the opcode and retain the exact pending definition code. *)
needs "../../proof/typed_forward.ml";;
needs "../../proof/late_code.ml";;

let ht_late_forward_spec =
 `!pc stack ra ctx k fresh.
    ~(k = 0) /\ k < 256 /\ ~(k = 98) /\ ~(k = 99) /\ ~(k = 65) /\ ~(k = 68) /\
    (k = 116 ==> val fresh <= 1) /\
    nonoverlapping (word(pc+191),38) (word_add ctx (word 400),8) /\
    ALL (nonoverlapping (word(pc+15185),3578)) (ht_outer_changes ctx) ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+18763)) ht_typedgate_mc /\
          bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          bytes_loaded s (word(pc+191)) ht_late_mc /\ ht_late_at pc k fresh s /\ read RSP s = stack /\ read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh)
     (\s. if ht_td_forward k fresh then
            read RIP s = ht_late_select pc k fresh /\ read RSP s = stack /\
            read (memory :> bytes64 (word_add ctx (word 400))) s = word k /\
            read (memory :> bytes64 (word_add ctx (word 392))) s = ht_td_flag k fresh
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (ht_td_forward_frame ctx)`;;

let HT_LATE_FORWARD = prove
 (ht_late_forward_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ASM_CASES_TAC `ht_late_hit k fresh` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_late_at;ASSUME `ht_late_hit k fresh`] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_late_at`)) THEN
    MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC;ARITH;
      prove(`191+(if p then 5799 else 38) = if p then 5990 else 229`,
        COND_CASES_TAC THEN ARITH_TAC);
      ARITH_RULE `191+5799=5990`; ARITH_RULE `191+38=229`]
     (SPECL [`pc+191`;`ctx:int64`;`k:num`;`fresh:int64`] HT_LATE_STORE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_WRITES) THEN
    ht_og_now THEN
    SUBGOAL_THEN `97 <= k` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_late_hit k fresh` THEN REWRITE_TAC[ht_late_hit] THEN STRIP_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ht_late_select;ht_td_forward;ht_td_flag;ht_td_forward_frame]];
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_late_at;ASSUME `~ht_late_hit k fresh`] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_late_at`)) THEN
    MP_TAC(SPEC_ALL HT_TD_FORWARD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN (MP_TAC o SPEC `s:x86state`) THEN
    ASM_REWRITE_TAC[ht_late_select]]);;

let HT_LATE_CLEAR = prove
 (`!pc ctx. ALL (nonoverlapping (word pc,LENGTH ht_drive_mc)) (ht_outer_changes ctx) ==>
    nonoverlapping (word(pc+191),38) (word_add ctx (word 400),8)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_outer_changes;ALL;fst HT_DRIVE_EXEC]) THEN
  REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC);;
