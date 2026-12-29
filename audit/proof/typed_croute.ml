(* The c preflight calls back into the older gate. The contiguous
   window ends just before the bijection subroutine. *)
needs "../../proof/typed_constant.ml";;

let ht_tc_code =
  let bytes = dest_list o rhs o concl in
  new_definition (mk_eq(`ht_tc_code:byte list`,
    mk_list(bytes ht_opaquegate_mc @ bytes ht_tg_code,`:byte`)));;

let HT_TC_EXEC = X86_MK_EXEC_RULE ht_tc_code;;

let HT_TC_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+3578)) ht_typedgate_mc ==>
    bytes_loaded s (word pc) ht_tc_code`,
  SUBGOAL_THEN `ht_tc_code = APPEND ht_opaquegate_mc ht_tg_code` SUBST1_TAC THENL
   [REWRITE_TAC[ht_tc_code;ht_opaquegate_mc;ht_tg_code;APPEND];ALL_TAC] THEN
  SIMP_TAC[bytes_loaded_append;GSYM WORD_ADD;fst HT_OG_EXEC;HT_TG_CODE]);;

let ht_tc_tag_frame = new_definition
 `ht_tc_tag_frame ctx =
    MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 400))]`;;

let HT_TC_TAG_KEEP = prove
 (`!ctx s t. ht_tc_tag_frame ctx s t ==>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ ht_protected [(word_add ctx (word 400),8)] s t`,
  REWRITE_TAC[ht_tc_tag_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let HT_TC_TAG = prove
 (`!pc ctx n.
    nonoverlapping (word pc,3928) (word_add ctx (word 400),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\ read RIP s = word(pc+3578) /\
          read RBX s = ctx /\ read RDX s = word 99 /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = n)
     (\s. (read RIP s = word(pc+126) \/ read RIP s = word(pc+3812)) /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = word 99)
     (ht_tc_tag_frame ctx)`,
  REWRITE_TAC[ht_tc_tag_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TC_EXEC (1--5) THEN
  ht_og_branch_tac HT_TC_EXEC `n:int64 = word 1` 6 THENL
   [X86_STEPS_TAC HT_TC_EXEC (7--15);X86_STEPS_TAC HT_TC_EXEC [7]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tc_decode_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3928);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\ read RIP s = word(pc+3812) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc+3834) /\ read RSP s = stack /\
          read R14 s = a /\ read R15 s = word(LENGTH bs) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (ht_op_frame stack)`;;

let HT_TC_DECODE = prove
 (ht_tc_decode_spec,
  REWRITE_TAC[ALL;ht_op_frame;C_ARGUMENTS;SOME_FLAGS;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TC_EXEC (1--5) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tc_code,HT_TC_EXEC,1022,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc + 1022`;`word_sub stack (word 8):int64`;`word(pc+3834):int64`] (6) THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tc_branch = new_definition
 `ht_tc_branch pc ctx a n i z s <=>
    read RIP s = word(pc+3639) \/
    ~(z = word 18446744073709551615) /\ read RDI s = a /\ read RSI s = n /\
    ((read RIP s = word(pc+3882) /\ read RAX s = i /\ read RDX s = z) \/
     read RIP s = word_sub (word pc) (word 582) /\ read RCX s = ctx /\ read RDX s = word 99)`;;

let ht_tc_branch_spec =
 `!pc ctx a n i z c. ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\
          read RIP s = word(pc+3834) /\ read RBX s = ctx /\ read RDX s = z /\ read RAX s = i /\
          read R14 s = a /\ read R15 s = n /\
          read (memory :> bytes8 (word_add a (word (1 * val n + 18446744073709551615)))) s = c)
     (ht_tc_branch pc ctx a n i z)
     ht_oq_branch_frame`;;

let HT_TC_BRANCH = prove
 (ht_tc_branch_spec,
  REWRITE_TAC[ht_oq_branch_frame;ht_tc_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TC_EXEC [1] THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_tc_branch] in
  let branch = FIRST_X_ASSUM (fun h ->
    let p,_ = dest_cond(rhs(concl h)) in
    ASM_CASES_TAC p THEN FIRST_X_ASSUM (fun c -> ASSUME_TAC (REWRITE_RULE[c] h))) in
  ht_og_branch_tac HT_TC_EXEC `z:int64 = word 18446744073709551615` 2 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TC_EXEC (3--6) THEN branch THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TC_EXEC (7--9) THEN
  let forward n =
    X86_STEPS_TAC HT_TC_EXEC (n--(n+3)) THEN done_tac THEN
    REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV in
  branch THENL [forward 10;ALL_TAC] THEN
  X86_STEPS_TAC HT_TC_EXEC [10;11] THEN branch THENL [forward 12;done_tac]);;

let ht_tc_push = new_definition
 `ht_tc_push stack =
    MAYCHANGE [RIP;RSP;RDI;RSI;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24))]`;;

let HT_TC_PUSH_KEEP = prove
 (`!stack s t. ht_tc_push stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 24),24)] s t`,
  REWRITE_TAC[ht_tc_push;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_tc_push_spec =
 `!pc stack ctx a n i z slots id.
    nonoverlapping (word pc,3928) (word_sub stack (word 24),24) /\ i < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\ read RIP s = word(pc+3882) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = n /\
          read RAX s = word i /\ read RDX s = z /\
          read (memory :> bytes64 (word_add ctx (word 96))) s = slots /\
          read (memory :> bytes64 (ht_cell slots i)) s = id)
     (\s. read RIP s = word(pc+3928) /\ read RSP s = word_sub stack (word 24) /\
          read (memory :> bytes64 (word_sub stack (word 24))) s = word(pc+3906) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = n /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a /\
          read RDI s = word_sub (word_add a n) z /\ read RSI s = z /\ read R8 s = id)
     (ht_tc_push stack)`;;

let HT_TC_PUSH = prove
 (ht_tc_push_spec,
  REWRITE_TAC[ht_tc_push;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add slots (word(8 * val(word i:int64))):int64 = word_add slots (word(8*i))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ADD_CLAUSES];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TC_EXEC (1--8) THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC);;

let ht_tc_pop = new_definition
 `ht_tc_pop stack =
    MAYCHANGE [RIP;RSP;RDI;RSI;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_TC_POP_KEEP = prove
 (`!stack s t. ht_tc_pop stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_tc_pop;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_tc_pop_spec =
 `!pc stack a n z.
    nonoverlapping (word pc,3928) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\ read RIP s = word(pc+3906) /\
          read RSP s = word_sub stack (word 16) /\ read RAX s = z /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = n /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a)
     (\s. read RIP s = word(pc+1328) /\ read R14 s = word 99 /\
          read RDI s = a /\ read RSI s = n /\
          (if z = word 0 then read RSP s = word_sub stack (word 8) /\
              read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+209)
           else read RSP s = stack))
     (ht_tc_pop stack)`;;

let HT_TC_POP = prove
 (ht_tc_pop_spec,
  REWRITE_TAC[ht_tc_pop;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TC_EXEC [1] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_TC_EXEC [2;3] THEN HT_PAIR_STACK_TAC THEN
  ht_og_branch_tac HT_TC_EXEC `z:int64 = word 0` 4 THEN
  X86_STEPS_TAC HT_TC_EXEC [5;6] THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC);;

let HT_TC_DECODED = prove
 (`!n bs s.
    ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s /\
    ~(read RDX s = word 18446744073709551615) ==>
    ?i ys. ht_decode_slot n (MAP val bs) = SOME(i,MAP val (ys:byte list)) /\
           read RAX s = word i /\ read RDX s = word(LENGTH ys) /\
           (?pre. bs = APPEND pre ys)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `ht_decode_slot n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_id_result;FST;SND] THENL
   [MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SLOT_TRAIL) THEN
  ASM_REWRITE_TAC[option_INJ;PAIR_EQ;LENGTH_MAP] THEN MESON_TAC[]);;

let ht_tc_decision = new_definition
 `ht_tc_decision pc ctx a bs n s <=>
    read RIP s = word(pc+3639) \/
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    ((read RIP s = word_sub (word pc) (word 582) /\ read RCX s = ctx /\ read RDX s = word 99) \/
     read RIP s = word(pc+3882) /\
      ?i ys. ht_decode_slot n (MAP val (bs:byte list)) = SOME(i,MAP val (ys:byte list)) /\
             read RAX s = word i /\ read RDX s = word(LENGTH ys) /\
             (?pre. bs = APPEND pre ys))`;;

let HT_TC_DECISION = prove
 (`!pc ctx a bs n u t.
    ht_id_result (ht_decode_slot n (MAP val bs)) u /\
    ht_tc_branch pc ctx a (word(LENGTH bs)) (read RAX u) (read RDX u) t ==>
    ht_tc_decision pc ctx a bs n t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tc_branch;ht_tc_decision] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`;`bs:byte list`;`u:x86state`] HT_TC_DECODED) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let ht_tc_decide_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3928);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tc_code /\ read RIP s = word(pc+3812) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RSP s = stack /\ ht_tc_decision pc ctx a bs n s)
     (\s t. ht_claim_regs s t /\ ht_protected [(word_sub stack (word 24),24)] s t)`;;

let HT_TC_DECIDE = prove
 (ht_tc_decide_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN (fun h ->
    LABEL_TAC "decode" (MATCH_MP HT_TC_DECODE h) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL] h)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN USE_THEN "decode" (fun d ->
    HT_CHAIN_TAC(SPEC `ctx:int64` d)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OP_KEEP)) THEN
  let args,tail = chop_list 4 (ht_oq_branch_args `pc:num` `ctx:int64` `a:int64`
    `word(LENGTH(bs:byte list)):int64` `u:x86state`) in
  HT_CHAIN_TAC(SPECL (args @ [`read RAX u`] @ tail) HT_TC_BRANCH) THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_TC_EXEC;ht_input;GSYM bytes_loaded] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_OQ_BRANCH_FRAME)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TC_DECISION (CONJ h k)))) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM ht_protected]);;
