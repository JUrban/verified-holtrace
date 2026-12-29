(* The c branch can reject immediately, delegate to the pure handler
   or call the qualified wrapper. Both handlers check the actual name,
   so soundness needs no assumption about the dispatcher's choice. *)
needs "../../proof/outer_qspace.ml";;
needs "../outer-proof/opaque_decode.ml";;

let ht_oq_branch = new_definition
 `ht_oq_branch pc ctx a n s <=>
    read RIP s = word(pc+737) \/
    read RDI s = a /\ read RSI s = n /\
    (read RIP s = word(pc+198) \/
     read RIP s = word_sub (word pc) (word 582) /\ read RCX s = ctx /\ read RDX s = word 99)`;;

let ht_oq_branch_frame = new_definition
 `ht_oq_branch_frame = MAYCHANGE [RIP;RAX;RDX;RCX;RDI;RSI] ,,
                        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OQ_BRANCH_FRAME = prove
 (`!s t. ht_oq_branch_frame s t ==> ht_og_saved s t`,
  REWRITE_TAC[ht_oq_branch_frame;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_oq_branch_spec =
 `!pc ctx a n z c. ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+148) /\ read RBX s = ctx /\ read RDX s = z /\
          read R14 s = a /\ read R15 s = n /\
          read (memory :> bytes8 (word_add a (word (1 * val n + 18446744073709551615)))) s = c)
     (ht_oq_branch pc ctx a n)
     ht_oq_branch_frame`;;

let HT_OQ_BRANCH = prove
 (ht_oq_branch_spec,
  REWRITE_TAC[ht_oq_branch_frame;ht_oq_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2] THEN
  let branch = FIRST_X_ASSUM (fun h ->
    let p,_ = dest_cond(rhs(concl h)) in
    ASM_CASES_TAC p THEN FIRST_X_ASSUM (fun c -> ASSUME_TAC (REWRITE_RULE[c] h))) in
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_oq_branch] in
  branch THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC (3--6) THEN branch THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC (7--9) THEN
  let forward n =
    X86_STEPS_TAC HT_OG_EXEC (n--(n+3)) THEN done_tac THEN
    REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV in
  branch THENL [forward 10;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [10;11] THEN branch THENL [done_tac;forward 12]);;

let ht_oq_branch_args pc ctx a n s =
  let v = vsubst [a,`a:int64`;n,`n:int64`;s,`s:x86state`]
    `read (memory :> bytes8 (word_add a (word (1 * val (n:int64) + 18446744073709551615)))) s` in
  [pc;ctx;a;n;mk_comb(`read RDX:x86state->int64`,s);v];;

let ht_oq_decide_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+126) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RSP s = stack /\ ht_oq_branch pc ctx a (word(LENGTH bs)) s)
     (\s t. ht_claim_regs s t /\ ht_protected [(word_sub stack (word 24),24)] s t)`;;

let HT_OQ_DECIDE = prove
 (ht_oq_decide_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN (fun h ->
    LABEL_TAC "decode" (MATCH_MP HT_OP_CONSTANT h) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL] h)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN USE_THEN "decode" (fun d ->
    HT_CHAIN_TAC(SPEC `ctx:int64` d)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OP_KEEP)) THEN
  HT_CHAIN_TAC(SPECL (ht_oq_branch_args `pc:num` `ctx:int64` `a:int64`
    `word(LENGTH(bs:byte list)):int64` `u:x86state`) HT_OQ_BRANCH) THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_OQ_BRANCH_FRAME)) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM ht_protected]);;
