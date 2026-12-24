(* The branch follows a successful singleton publication. Read back the
   actual physical slot from the archive, independent of the manifest. *)
needs "../../proof/anchor_route.ml";;

let HT_AN_ARCHIVE = prove
 (`!cells ends used tms db tm s.
    ht_archive cells ends (SUC used) tms (CONS ([],tm) db) s /\ SUC used < 2 EXP 64 ==>
    ht_boundary ends (SUC(LENGTH db)) s = word(SUC used) /\
    ?i. ht_slot tms i tm /\
        read (memory :> bytes64 (ht_cell cells used)) s = word i`,
  REWRITE_TAC[ht_archive;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`LENGTH(db:(term list#term)list)`;`[]:term list,tm:term`]) THEN
  REWRITE_TAC[ht_slot;LENGTH;LT;ARITH_RULE `SUC i - 1 - i = 0`;EL;HD] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` (X_CHOOSE_THEN `ids:num list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `start + LENGTH(ids:num list) = SUC used` ASSUME_TAC THENL
   [SUBGOAL_THEN `start + LENGTH(ids:num list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `word(start + LENGTH(ids:num list)):int64 = word(SUC used)` MP_TAC THENL
     [ASM_MESON_TAC[];ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT]];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_IDS_LENGTH) THEN
  MP_TAC(ISPEC `ids:num list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH;NOT_SUC;SUC_INJ;LENGTH_EQ_NIL]) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `t = []:num list` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_sequent_ids;MAP;APPEND;CONS_11;ALL;ht_interval;REVERSE;
    HT_ARENA_CONS;LENGTH;MULT_CLAUSES;WORD_ADD_0;ADD_CLAUSES;SUC_INJ]) THEN
  EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[ht_cell] THEN ASM_MESON_TAC[]);;

let HT_AN_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\ read RIP s = word(pc+59) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_ANCHOR_EXEC [1;2;3] THEN
  TRY MONOTONE_MAYCHANGE_TAC);;

let ht_an_fetch_frame = new_definition
 `ht_an_fetch_frame stack =
    MAYCHANGE [RIP;RAX;RSP;RCX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_an_fetch_d_spec =
 `!pc stack ctx pin cells ends n used i.
    nonoverlapping (word pc,147) (word_sub stack (word 8),8) /\
    n < 2 EXP 64 /\ SUC used < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\ read RIP s = word(pc+59) /\
          read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 496))) s = pin /\
          ht_boundary ends n s = word(SUC used) /\
          read (memory :> bytes64 (ht_cell cells used)) s = word i)
     (\s. read RIP s = word_sub (word pc) (word 9795) /\
          read RSP s = word_sub stack (word 8) /\ read RAX s = word i /\ read RSI s = pin /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+121))
     (ht_an_fetch_frame stack)`;;

let HT_AN_FETCH_D = prove
 (ht_an_fetch_d_spec,
  REWRITE_TAC[ht_an_fetch_frame;ht_boundary;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add cells (word(8 * val(word(SUC used):int64) + 18446744073709551608)):int64 =
                ht_cell cells used` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ht_cell;
      ARITH_RULE `8*SUC d+18446744073709551608=8*d+18446744073709551616`] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ANCHOR_EXEC (1--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC THEN ht_an_displacement);;

let HT_AN_FETCH_C = prove
 (`!pc stack ctx pin i.
    nonoverlapping (word pc,147) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\ read RIP s = word(pc+59) /\
          read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word 1 /\
          read (memory :> bytes64 (word_add ctx (word 496))) s = pin /\
          read R14 s = word(SUC i))
     (\s. read RIP s = word_sub (word pc) (word 9795) /\
          read RSP s = word_sub stack (word 8) /\ read RAX s = word i /\ read RSI s = pin /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+121))
     (ht_an_fetch_frame stack)`,
  REWRITE_TAC[ht_an_fetch_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ANCHOR_EXEC (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ADD1;WORD_ADD] THEN TRY MONOTONE_MAYCHANGE_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN ht_an_displacement THEN REWRITE_TAC[WORD_ADD_0]);;

(* The comparison reads either the very slot installed by C or
   the final cell of a freshly published singleton D theorem. *)
let ht_an_reference = new_definition
 `ht_an_reference ctx i s <=>
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 1 /\ read R14 s = word(SUC i) \/
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
    ?n used cells ends.
      n < 2 EXP 64 /\ SUC used < 2 EXP 64 /\
      read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
      read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
      read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
      ht_boundary ends n s = word(SUC used) /\
      read (memory :> bytes64 (ht_cell cells used)) s = word i`;;

let ht_an_source = new_definition
 `ht_an_source ctx tms tm s <=> ?i. ht_slot tms i tm /\ ht_an_reference ctx i s`;;

let HT_AN_FETCH = prove
 (`!pc stack ctx pin i.
    nonoverlapping (word pc,147) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\ read RIP s = word(pc+59) /\
          read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 496))) s = pin /\ ht_an_reference ctx i s)
     (\s. read RIP s = word_sub (word pc) (word 9795) /\
          read RSP s = word_sub stack (word 8) /\ read RAX s = word i /\ read RSI s = pin /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+121))
     (ht_an_fetch_frame stack)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_an_reference] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [MP_TAC(SPEC_ALL HT_AN_FETCH_C);MP_TAC(SPEC_ALL HT_AN_FETCH_D)] THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]);;

let HT_AN_FETCH_KEEP = prove
 (`!stack s t. ht_an_fetch_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_an_fetch_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_an_cursor = new_definition
 `ht_an_cursor ctx pin n s <=>
    read (memory :> bytes64 (word_add ctx (word 496))) s = pin /\
    read (memory :> bytes64 (word_add ctx (word 504))) s = word n`;;

let ht_an_advance_frame = new_definition
 `ht_an_advance_frame ctx =
    ht_sm_return_frame ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 496));
               memory :> bytes64 (word_add ctx (word 504))]`;;

let HT_AN_ADVANCE_KEEP = prove
 (`!ctx s t. ht_an_advance_frame ctx s t ==>
    ht_claim_regs s t /\ ht_protected [(word_add ctx (word 496),16)] s t`,
  REWRITE_TAC[ht_an_advance_frame;ht_sm_return_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_an_advance_spec =
 `!pc stack ra ctx pin n hit.
    ALL (nonoverlapping (word_add ctx (word 496),16)) [(word pc,147);(stack,8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\ read RIP s = word(pc+121) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RAX s = (if hit then word 1 else word 0) /\
          ht_an_cursor ctx pin (SUC n) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          (if hit then ht_an_cursor ctx (word_add pin (word 16)) n s
           else ht_an_cursor ctx pin (SUC n) s))
     (ht_an_advance_frame ctx)`;;

let HT_AN_ADVANCE = prove
 (ht_an_advance_spec,
  REWRITE_TAC[ALL;ht_an_cursor;ht_an_advance_frame;ht_sm_return_frame;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `hit:bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THENL [X86_STEPS_TAC HT_ANCHOR_EXEC (1--6);
    X86_STEPS_TAC HT_ANCHOR_EXEC (1--4)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_SUB_ADD] THEN TRY MONOTONE_MAYCHANGE_TAC);;
