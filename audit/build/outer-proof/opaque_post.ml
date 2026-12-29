(* The instruction at offset 54 of the outer driver jumps to the
   second entry of the extension. A failed operation requires no access
   to the partially updated state. *)
needs "../outer-proof/opaque_binders.ml";;

let ht_og_neg = WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`;;

let ht_og_post_out = new_definition
 `ht_og_post_out pc prop s <=>
    read RIP s = word_sub (word pc) (word 15104) /\ read RAX s = word 0 \/
    read RIP s = word_sub (word pc) (word 15126) /\ prop`;;

let HT_OG_STOP = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+5) /\ read RAX s = word 0)
     (\s. ht_og_post_out pc F s)
     ht_og_ro`,
  REWRITE_TAC[ht_og_ro;ht_og_post_out;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_og_post_out;WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let HT_OG_OUT = prove
 (`!pc prop. ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ ht_og_accept pc 1017 prop s)
     (ht_og_post_out pc prop) ht_og_ro`,
  REWRITE_TAC[ht_og_ro;ht_og_post_out;ht_og_accept;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [X86_STEPS_TAC HT_OG_EXEC [1;2];X86_STEPS_TAC HT_OG_EXEC [1]] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_og_post_out;WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let ht_og_dest = new_definition
 `ht_og_dest k = if k = word 102:int64 then 916 else if k = word 70 then 893
                 else if k = word 83 then 857 else 1017`;;

let ht_og_dispatch_spec =
 `!pc ctx k z. ~(z = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+5) /\ read RAX s = z /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = k)
     (\s. read RIP s = word(pc+ht_og_dest k)) ht_og_ro`;;

let HT_OG_DISPATCH = prove
 (ht_og_dispatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_og_dest;ht_og_ro;SOME_FLAGS] THEN DISCH_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN X86_STEPS_TAC HT_OG_EXEC (3--5) THEN
  ht_og_branch `k:int64 = word 102` 6 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [7] THEN ht_og_branch `k:int64 = word 70` 8 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [9] THEN ht_og_branch `k:int64 = word 83` 10 THEN done_tac);;

let HT_OG_START_S = prove
 (`!pc ctx p n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+857) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = n)
     (\s. read RIP s = word(pc+871) /\ ht_og_cursor p n s)
     ht_og_ro`,
  REWRITE_TAC[ht_og_ro;ht_og_cursor;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_og_inst_spec =
 `!il pc ctx tms p. 2 * LENGTH il < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+857) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH il) /\
          ht_og_ready ctx tms s /\ ht_sb_input tms p il s)
     (ht_og_accept pc 1017 (ALL (\q. ht_user_var (SND q)) il)) ht_og_saved`;;

let HT_OG_INST = prove
 (ht_og_inst_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`p:int64`;`word(2*LENGTH(il:(term#term)list)):int64`]
       HT_OG_START_S) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_og_step `u:x86state` THEN ht_og_same `u:x86state` THEN
  MP_TAC(SPECL [`il:(term#term)list`;`pc:num`;`ctx:int64`;`tms:term list`;`p:int64`] HT_OG_SOURCES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OG_INPUT THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[] THEN ht_og_join `u:x86state`]);;

let ht_og_need = new_definition
 `ht_og_need k ctx (tys:type list,tms,db:(term list#term)list,ns:(num list)list,pending) s <=>
    ht_og_ready ctx tms s /\
    (k = 102 ==> ?x ty b more. tms = CONS (Abs x ty b) more) /\
    (k = 70 ==> ?i x j. pending = SOME(HAbs x j) /\ ht_slot tms i x /\
        read (memory :> bytes64 (word_add ctx (word 160))) s = word i) /\
    (k = 83 ==> ?j il p. pending = SOME(HInst j il) /\ 2 * LENGTH il < 2 EXP 64 /\
        read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
        read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH il) /\
        ht_sb_input tms p il s)`;;

let ht_og_filter_spec =
 `!pc ctx k st. k < 256 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RIP s = word(pc+ht_og_dest (word k)) /\ ht_og_need k ctx st s)
     (ht_og_accept pc 1017 (ht_overlay_filter k st)) ht_og_saved`;;

let HT_OG_DEST = prove
 (`!k. k < 256 ==> ht_og_dest (word k) =
        if k = 102 then 916 else if k = 70 then 893 else if k = 83 then 857 else 1017`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_og_dest;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_OG_FILTER = prove
 (ht_og_filter_spec,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`pc:num`;`ctx:int64`;`k:num`;`tys:type list`;`tms:term list`;
    `db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HT_OG_DEST;ensures;ht_og_need;ht_overlay_filter] THEN
  X_GEN_TAC `s:x86state` THEN
  let hit = ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC in
  let finish = GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ht_og_now THEN ASM_REWRITE_TAC[option_INJ;FORALL_UNWIND_THM1;FORALL_UNWIND_THM2;
                                 ht_named_permitted;HD;ht_binder_ok] in
  ASM_CASES_TAC `k = 102` THENL
   [hit THEN SUBST_ALL_TAC (ASSUME `tms = CONS (Abs x ty b) more`) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`more:term list`;`x:string`;`ty:type`;`b:term`] HT_OG_F) THENL
     [ASM_REWRITE_TAC[];finish];ALL_TAC] THEN
  ASM_CASES_TAC `k = 70` THENL
   [hit THEN MP_TAC(SPECL [`pc:num`;`ctx:int64`;`tms:term list`;`i:num`;`x:term`] HT_OG_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];finish];ALL_TAC] THEN
  ASM_CASES_TAC `k = 83` THENL
   [hit THEN MP_TAC(SPECL [`il:(term#term)list`;`pc:num`;`ctx:int64`;`tms:term list`;`p:int64`] HT_OG_INST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];finish];
    hit THEN ht_og_now THEN ASM_REWRITE_TAC[ht_og_accept;ht_og_saved;ht_claim_regs]]);;

let HT_OG_NEED_KEEP = prove
 (`!pc ctx k st s t.
    bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
    ht_og_need k ctx st s /\ ht_og_saved s t
    ==> bytes_loaded t (word pc) ht_opaquegate_mc /\ read RBX t = ctx /\ ht_og_need k ctx st t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_og_need] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`ctx:int64`;`k:num`;`tms:term list`;
    `pending:ht_rule option`;`s:x86state`;`t:x86state`] THEN
  STRIP_TAC THEN ht_og_same `t:x86state` THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_saved] (ASSUME `ht_og_saved s t`)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (fun th -> if is_imp(concl th) then MP_TAC th else failwith "condition") THEN
  ASM_MESON_TAC[HT_OG_INPUT]);;

let ht_og_post_spec =
 `!pc ctx k st z. k < 256 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RIP s = word(pc+5) /\ read RAX s = z /\
          (~(z = word 0) ==> ht_og_need k ctx st s /\
            read (memory :> bytes64 (word_add ctx (word 400))) s = word k))
     (ht_og_post_out pc (~(z = word 0) /\ ht_overlay_filter k st)) ht_og_saved`;;

let HT_OG_POST = prove
 (ht_og_post_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN ASM_CASES_TAC `z:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_OG_STOP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_SIMP_TAC[HT_OG_SAVED];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word k:int64`;`z:int64`] HT_OG_DISPATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_og_step `u:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`k:num`;
      `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`] HT_OG_FILTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPECL [`pc:num`;`ctx:int64`;`k:num`;
      `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;`s:x86state`;`u:x86state`]
      HT_OG_NEED_KEEP) THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_og_saved s v` ASSUME_TAC THENL [ht_og_join `u:x86state`;ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ht_overlay_filter k st`] HT_OG_OUT) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_OG_CODE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_OG_SAVED)) THEN
  ht_og_now THEN ASM_REWRITE_TAC[] THEN ht_og_join `v:x86state`);;
