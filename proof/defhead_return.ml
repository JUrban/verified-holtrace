(* The body ID is passed through unchanged. The type and suffix IDs
   on a successful return come from the variable actually read. *)
needs "../../proof/defhead_var.ml";;

let ht_dh_exit = new_definition
 `ht_dh_exit = MAYCHANGE [RIP;RSP;RAX;R8;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_dh_post = new_definition
 `ht_dh_post s t <=> read memory t = read memory s /\ ht_claim_regs s t`;;

let HT_DH_EXIT = prove
 (`!s t. ht_dh_exit s t ==> ht_dh_post s t /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_dh_exit;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_DH_RETURN = prove
 (`!pc stack ra ok r ty. ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\
          read RIP s = word(pc + (if ok then 100 else 92)) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read R9 s = r /\ read RBP s = ty)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if ok then read RAX s = word 1 /\ read R8 s = r /\ read RCX s = ty
           else read RAX s = word 0)) ht_dh_exit`,
  REWRITE_TAC[ht_dh_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_DH_EXEC (1--4);X86_STEPS_TAC HT_DH_EXEC [1;2]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_defhead_spec =
 `!pc stack ra nb tb mb names types nodes p xs name c k i l r.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\
    word_zx k:byte = word(ht_ascii c) /\ nodes (val i) l ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read R8 s = i /\ read R9 s = r /\ read RDX s = mb /\ read RDI s = nb /\ read RSI s = p /\
          read R11 s = k /\ read RCX s = word(LENGTH xs) /\ ht_input s p xs /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ read R8 s = r /\
           names (val(read R14 s)) name /\
           ?ty. l = Var (CONS c name) ty /\ types (val(read RCX s)) ty))
     ht_dh_post`;;

let ht_dh_params =
 [`pc:num`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`;`p:int64`;`xs:byte list`;
  `name:string`;`c:char`;`k:int64`];;

let HT_DEFHEAD = prove
 (ht_defhead_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_dh_post] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_dh_params @ [`i:int64`;`l:term`]) HT_DH_VAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_dh_preserve) THEN
  let ret flag = HT_CHAIN_TAC(REWRITE_RULE[]
    (SPECL [`pc:num`;`stack:int64`;`ra:int64`;flag;`r:int64`;`read RBP t`] HT_DH_RETURN)) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] in
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ret `F`;ret `T`] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_DH_EXIT)) THEN
  ht_dh_pass THEN DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[]);;
