(* The pending definition flag has four cases. 0 and 1 retain the
   classical behavior. Values >=2 reserve the next claim for A or D.
   Only declarations and name records may intervene. *)
needs "../../proof/typed_program.ml";;

let ht_tg_route = new_definition
 `ht_tg_route (tag:int64) (fresh:int64) (pending:int64) =
    if tag = word 98 then 108 else
    if tag = word 99 then 213 else
    if tag = word 116 then (if val fresh <= 1 then 56 else 96) else
    if 97 <= val tag then 56 else
    if tag = word 47 then 56 else
    if 1 < val fresh then 61 else
    if tag = word 65 then (if pending = word 0 then 162 else 61) else
    if tag = word 68 then (if pending = word 0 then 74 else 61) else 56`;;

let ht_tg_step = new_definition
 `ht_tg_step = MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_TG_STEP = prove
 (`!s t. ht_tg_step s t ==>
    ht_og_saved s t /\ read RDX t = read RDX s /\ read RCX t = read RCX s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_tg_step;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_tg_route_spec =
 `!pc ctx tag fresh pending.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tg_code /\ read RIP s = word pc /\
          read RBX s = ctx /\ read RDX s = tag /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = pending)
     (\s. read RIP s = word(pc + ht_tg_route tag fresh pending))
     ht_tg_step`;;

let ht_tg_done =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_tg_route] THEN TRY MONOTONE_MAYCHANGE_TAC;;

let ht_tg_eq n test =
  X86_STEPS_TAC HT_TG_EXEC [n] THEN ht_og_branch_tac HT_TG_EXEC test (n+1);;

let ht_tg_pending =
  ht_tg_done THEN REWRITE_TAC[WORD_SUB_0;VAL_EQ_0] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_CASES_TAC `pending:int64 = word 0` THEN ASM_REWRITE_TAC[];;

let HT_TG_ROUTE = prove
 (ht_tg_route_spec,
  REWRITE_TAC[ht_tg_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_tg_eq 1 `tag:int64 = word 98` THENL [ht_tg_done;ALL_TAC] THEN
  ht_tg_eq 3 `tag:int64 = word 99` THENL [ht_tg_done;ALL_TAC] THEN
  ht_tg_eq 5 `tag:int64 = word 116` THENL
   [X86_STEPS_TAC HT_TG_EXEC [7;8] THEN ht_tg_done THEN
    REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_1;GSYM LE_LT] THEN COND_CASES_TAC THEN REWRITE_TAC[];
    X86_STEPS_TAC HT_TG_EXEC [7]] THEN
  ht_og_branch_tac HT_TG_EXEC `val(tag:int64) < 97` 8 THENL [ALL_TAC;ht_tg_done THEN ASM_ARITH_TAC] THEN
  ht_tg_eq 9 `tag:int64 = word 47` THENL
   [ht_tg_done THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    X86_STEPS_TAC HT_TG_EXEC [11;12]] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_WORD_1;GSYM LE_LT;NOT_LE]) THEN
  ASM_CASES_TAC `1 < val(fresh:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ht_tg_done THEN ASM_REWRITE_TAC[GSYM NOT_LT];ALL_TAC] THEN
  ht_tg_eq 13 `tag:int64 = word 65` THENL
   [X86_STEPS_TAC HT_TG_EXEC [15;16] THEN ht_tg_pending;
    ht_tg_eq 15 `tag:int64 = word 68` THENL
     [X86_STEPS_TAC HT_TG_EXEC [17;18] THEN ht_tg_pending;
      ht_tg_done THEN ASM_REWRITE_TAC[GSYM NOT_LT]]]);;

let HT_TG_RETURN = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tg_code /\ read RIP s = word(pc+61) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TG_EXEC (1--2));;

let HT_TG_PREVIOUS = prove
 (`!pc.
    ensures x86
     (\s. bytes_loaded s (word(pc+3578)) ht_tg_code /\ read RIP s = word((pc+3578)+56))
     (\s. read RIP s = word pc) ht_tg_step`,
  REWRITE_TAC[ht_tg_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TG_EXEC [1] THEN
  TRY MONOTONE_MAYCHANGE_TAC THEN CONV_TAC WORD_RULE);;

let ht_tg_status = new_definition
 `ht_tg_status ctx ds req s <=>
    let pending = read (memory :> bytes64 (word_add ctx (word 152))) s in
    let fresh = read (memory :> bytes64 (word_add ctx (word 392))) s in
    (fresh = word 0 /\
       (if pending = word 0 then req = HIdle else ?r. req = HOrdinary r)) \/
    (pending = word 0 /\
       (fresh = word 1 /\ (?name body p. req = HIntroduce (HDefine name body) p) \/
        ht_dr_pending ctx ds req s))`;;

let HT_TG_THRESHOLD = prove
 (`!ctx ds req s.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_dr_pending ctx ds req s ==>
    1 < val(read (memory :> bytes64 (word_add ctx (word 392))) s) /\
    ~ht_full_replaceable req`,
  REWRITE_TAC[ht_dr_pending] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DR_MEMBER) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_dr_row]) THEN
  ASM_REWRITE_TAC[ht_dr_request;ht_full_replaceable] THEN TRY COND_CASES_TAC THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `2 < 2 EXP 64`] THEN
  TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  SUBGOAL_THEN `3+i < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT;th]) THEN ASM_ARITH_TAC);;

let HT_TG_STATUS = prove
 (`!ctx ds req s.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_tg_status ctx ds req s ==>
    (ht_dr_pending ctx ds req s <=>
       1 < val(read (memory :> bytes64 (word_add ctx (word 392))) s)) /\
    (ht_full_replaceable req <=>
       val(read (memory :> bytes64 (word_add ctx (word 392))) s) <= 1 /\
       read (memory :> bytes64 (word_add ctx (word 152))) s = word 0)`,
  REWRITE_TAC[ht_tg_status;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC_ALL HT_TG_THRESHOLD) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_full_replaceable;ht_subset_entry]) THEN
  ASM_REWRITE_TAC[ht_full_replaceable;ht_subset_entry;VAL_WORD_0;VAL_WORD_1;GSYM NOT_LT] THEN
  ASM_MESON_TAC[ARITH_RULE `~(1 < 0) /\ ~(1 < 1)`;VAL_WORD_0;VAL_WORD_1]);;

let HT_TG_REPRESENTATION = prove
 (`!ctx ds req s tm.
    ht_dr_pending ctx ds req s /\
    ~(read (memory :> bytes64 (word_add ctx (word 392))) s = word 2) /\
    ht_exact_claim ds req tm ==>
    ?n k a b vs pred. MEM (HSubset n k a b vs pred) ds /\
                      tm = SND(ht_bijections k a b vs pred)`,
  REWRITE_TAC[ht_dr_pending;ht_exact_claim] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `d:ht_entry`
    (X_CHOOSE_THEN `rep:bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rep:bool` ASSUME_TAC THENL
   [ASM_CASES_TAC `rep:bool` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~rep`]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DR_MEMBER) THEN
  MP_TAC(SPEC `d:ht_entry` (cases "ht_entry")) THEN
  DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_subset_entry;HT_DR_FACT;ht_bj_fact]) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a0:string`;`a1:num`;`a2:string`;`a3:string`;`a4:string list`;`a5:term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[injectivity "ht_request"]);;
