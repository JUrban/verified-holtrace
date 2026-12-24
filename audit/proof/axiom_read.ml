(* The fast path accepts only the adjacent X! and t! form. No other
   operand can enter the statement comparator through this branch. *)
needs "../outer-proof/opaque_gate.ml";;
needs "../../proof/manifest_scan.ml";;

let ht_xr_frame = new_definition
 `ht_xr_frame = MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_XR_KEEP = prove
 (`!s t. ht_xr_frame s t ==> ht_og_saved s t /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_xr_frame;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_xr_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0] o CONV_RULE WORD_REDUCE_CONV) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_OG_EXEC [n];;

let ht_xr_done = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let HT_XR_BEGIN = prove
 (`!pc ctx wait len.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3421) /\
          read RBX s = ctx /\ read RSI s = len /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait)
     (\s. read RIP s = word(pc+3573) \/
          read RIP s = word(pc+3445) /\ wait = word 0 /\ len = word 1)
     ht_xr_frame`,
  REWRITE_TAC[ht_xr_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_xr_branch `wait:int64 = word 0` 2 THENL
   [X86_STEPS_TAC HT_OG_EXEC [3] THEN ht_xr_branch `len:int64 = word 1` 4;ALL_TAC] THEN ht_xr_done);;

let HT_XR_MORE = prove
 (`!pc a b n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3445) /\
          read RDI s = a /\ read (memory :> bytes8 a) s = b /\ read R13 s = n)
     (\s. read RIP s = word(pc+3573) \/
          read RIP s = word(pc+3456) /\ b = word 33 /\ 3 <= val n)
     ht_xr_frame`,
  REWRITE_TAC[ht_xr_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_xr_branch `b:byte = word 33` 2 THENL
   [X86_STEPS_TAC HT_OG_EXEC [3] THEN ht_xr_branch `val(n:int64) < 3` 4;ALL_TAC] THEN
  ht_xr_done THEN ASM_REWRITE_TAC[GSYM NOT_LT]);;

let HT_XR_PAIR = prove
 (`!pc a b c d.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3456) /\
          read R12 s = a /\ read (memory :> bytes8 a) s = b /\
          read (memory :> bytes8 (word_add a (word 1))) s = c /\
          read (memory :> bytes8 (word_add a (word 2))) s = d)
     (\s. read RIP s = word(pc+3573) \/
          read RIP s = word(pc+3479) /\ b = word 116 /\ c = word 33 /\ d = word 10)
     ht_xr_frame`,
  REWRITE_TAC[ht_xr_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_xr_branch `b:byte = word 116` 2 THENL
   [X86_STEPS_TAC HT_OG_EXEC [3] THEN ht_xr_branch `c:byte = word 33` 4 THENL
     [X86_STEPS_TAC HT_OG_EXEC [5] THEN ht_xr_branch `d:byte = word 10` 6;ALL_TAC];ALL_TAC] THEN
  ht_xr_done);;

let HT_XR_SLOT = prove
 (`!pc ctx n. n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3479) /\
          read RBX s = ctx /\ read (memory :> bytes64 (word_add ctx (word 128))) s = word n)
     (\s. read RIP s = word(pc+3573) \/
          read RIP s = word(pc+3494) /\ ~(n = 0) /\ read RAX s = word(n-1))
     ht_xr_frame`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[ht_xr_frame;SOME_FLAGS] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ht_xr_branch `word n:int64 = word 0` 3 THENL
   [ht_xr_done;X86_STEPS_TAC HT_OG_EXEC [4] THEN ht_xr_done] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `~(n = 0) ==> 1 <= n`]);;

let HT_XR_INPUT = prove
 (`!xs. LENGTH (xs:byte list) = 1 ==> ?b. xs = [b]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ARITH;CONS_11;ARITH_RULE `SUC n = 1 <=> n = 0`;
    LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let HT_XR_TRIPLE = prove
 (`!xs. 3 <= LENGTH (xs:byte list) ==> ?b c d rest. xs = CONS b (CONS c (CONS d rest))`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[LENGTH;ARITH;CONS_11] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC (ISPEC `a1:byte list` list_CASES) THEN
  REWRITE_TAC[LENGTH;ARITH;CONS_11] THEN
  STRUCT_CASES_TAC (ISPEC `t:byte list` list_CASES) THEN
  REWRITE_TAC[LENGTH;ARITH;CONS_11] THEN MESON_TAC[]);;

let ht_xr_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_og_saved;ht_claim_regs];;

let ht_xr_keep = STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_XR_KEEP;;

let ht_xr_reject =
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_xr_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_xr_pass;ALL_TAC];;

let ht_xr_mem = [bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];;

let ht_xr_read_spec =
 `!pc ctx a xs u more wait n.
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3421) /\
          read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\
          read R12 s = u /\ read R13 s = word(LENGTH more) /\
          ht_input s a xs /\ ht_input s u more /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word n)
     (\s. read RIP s = word(pc+3573) \/
          read RIP s = word(pc+3494) /\ read RAX s = word(n-1) /\ ~(n = 0) /\
          wait = word 0 /\ xs = [word 33] /\
          ?rest. more = CONS (word 116) (CONS (word 33) (CONS (word 10) rest)))
     ht_og_saved`;;

let HT_XR_READ = prove
 (ht_xr_read_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`wait:int64`;`word(LENGTH(xs:byte list)):int64`] HT_XR_BEGIN) THENL
   [ASM_REWRITE_TAC[];ht_xr_reject] THEN
  SUBGOAL_THEN `LENGTH(xs:byte list) = 1` (X_CHOOSE_THEN `b:byte` SUBST_ALL_TAC o MATCH_MP HT_XR_INPUT) THENL
   [ASM_MESON_TAC[HT_MF_SIZE;ARITH_RULE `1 < 2 EXP 64`];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_INPUT_CONS]) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:byte`;`word(LENGTH(more:byte list)):int64`] HT_XR_MORE) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_xr_mem) THEN ASM_REWRITE_TAC ht_xr_mem;ht_xr_reject] THEN
  SUBGOAL_THEN `3 <= LENGTH(more:byte list)`
   (X_CHOOSE_THEN `e:byte` (X_CHOOSE_THEN `f:byte` (X_CHOOSE_THEN `g:byte`
     (X_CHOOSE_THEN `tail:byte list` SUBST_ALL_TAC))) o MATCH_MP HT_XR_TRIPLE) THENL
   [UNDISCH_TAC `3 <= val(word(LENGTH(more:byte list)):int64)` THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_INPUT_CONS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `1+1=2`]) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`u:int64`;`e:byte`;`f:byte`;`g:byte`] HT_XR_PAIR) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_xr_mem) THEN ASM_REWRITE_TAC ht_xr_mem;ht_xr_reject] THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`n:num`] HT_XR_SLOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_xr_mem) THEN ASM_REWRITE_TAC ht_xr_mem;
    ht_xr_reject THEN ht_xr_pass THEN DISJ2_TAC THEN EXISTS_TAC `tail:byte list` THEN REWRITE_TAC[]]);;
