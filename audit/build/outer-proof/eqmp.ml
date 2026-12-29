(* Check the claimed theorem is Boolean and orient EQ_MP as an equation test. *)
needs "../outer-proof/deduct.ml";;

let ht_orient_mc = define_assert_from_elf "ht_orient_mc" "../orient.o"
 ([0x41;0x89;0xc0;0x49;0xff;0xc8;0x49;0xc1;0xe0;0x04;0x4c;0x8b;
   0x4f;0x20;0x4b;0x83;0x3c;0x01;0x00;0x74;0x03;0x31;0xc0;0xc3;
   0x49;0x89;0xc0;0x4c;0x89;0xd8;0x49;0x89;0xcb;0x4c;0x89;0xc1]);;

let HT_ORIENT_EXEC = X86_MK_EXEC_RULE ht_orient_mc;;

let ht_orient_frame = new_definition
 `ht_orient_frame = MAYCHANGE [RIP;RSP;RAX;R8;R9;R11;RCX] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_orient_spec =
 `!pc stack ctx ra tb x y z k.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_orient_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read R11 s = x /\ read RCX s = y /\ read RAX s = z /\
          read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx z:int32)))) s = k)
     (\s. if k = word 0 then read RIP s = word(pc+36) /\ read RSP s = stack /\
            read R11 s = y /\ read RCX s = z /\ read RAX s = x
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_orient_frame`;;

let HT_ORIENT = prove
 (ht_orient_spec,
  REWRITE_TAC[ht_orient_frame;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ORIENT_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `k:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ORIENT_EXEC [6] THENL
   [X86_STEPS_TAC HT_ORIENT_EXEC (7--10);X86_STEPS_TAC HT_ORIENT_EXEC [7;8]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ORIENT_FRAME = prove
 (`!s t. ht_orient_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RDI t = read RDI s /\ read RSI t = read RSI s /\ read RDX t = read RDX s`,
  REWRITE_TAC[ht_orient_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_eqmp_body = new_definition
 `ht_eqmp_body = APPEND ht_orient_mc ht_match_equation_mc`;;

let ht_eqmp_check_spec = `ht_conclusion_check ht_eqmp_body 80`;;

let HT_EQMP_CHECK = prove
 (ht_eqmp_check_spec,
  REWRITE_TAC[ht_conclusion_check;ht_eqmp_body;LENGTH_APPEND;bytes_loaded_append;
    GSYM WORD_ADD;fst HT_ORIENT_EXEC;HT_MATCH_EQUATION_LENGTH;ensures] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`tb:int64`;
    `x:int64`;`y:int64`;`z:int64`;
    `read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx (z:int64):int32)))) s`] HT_ORIENT)
    THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ORIENT_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC;STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_claim_regs]] THEN
  SUBGOAL_THEN `ht_wt p /\ typeof p = Bool` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GOAL_BOOL_WORD];ALL_TAC] THEN
  MP_TAC(SPECL [`pc+36`;`stack:int64`;`ctx:int64`;`ra:int64`;`cache:int64`;
      `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`m:int64->byte`;`f:ht_local->int64`;`g:int64->ht_local`;
      `right:term`;`p:term`;`left:term`;`y:int64`;`z:int64`;`x:int64`] HT_MATCH_EQUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes u` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GOAL_GRAPH_MEMORY];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE;bytes_loaded]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;bytes_loaded] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_claim_regs;GSYM ADD_ASSOC] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[ht_concludes;ARITH_EQ] THEN
  MAP_EVERY EXISTS_TAC [`l:term`;`r:term`] THEN ASM_REWRITE_TAC[]);;

(* The EQ_MP guard skips exactly 658 bytes for the other tags. *)


let ht_guardeqmp_mc = define_assert_from_elf "ht_guardeqmp_mc" "../guardeqmp.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x50;0x0f;0x85;0x92;0x02;
   0x00;0x00]);;

let HT_GUARDEQMP_EXEC = X86_MK_EXEC_RULE ht_guardeqmp_mc;;

let HT_EQMP_GUARD = prove
 (`ht_guard ht_guardeqmp_mc 80 658`,ht_guard_tac HT_GUARDEQMP_EXEC 80);;

let ht_eqmp_mc = new_definition
 `ht_eqmp_mc = APPEND ht_guardeqmp_mc
     (APPEND (APPEND ht_triple_mc ht_eqmp_body) ht_sets_mc)`;;

let HT_EQMP_VALIDATOR = prove
 (`ht_cached_validator ht_eqmp_mc 80`,
  REWRITE_TAC[ht_eqmp_mc] THEN MATCH_MP_TAC HT_GUARD_BINARY THEN
  EXISTS_TAC `658` THEN REWRITE_TAC[HT_EQMP_GUARD;HT_EQMP_CHECK;ht_binary_tag]);;

let HT_EQMP_SKIP = prove
 (`!t. ~(word t:int64 = word 80) ==> ht_skip_validator ht_eqmp_mc t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_eqmp_mc] THEN MATCH_MP_TAC HT_GUARD_SKIP THEN
  MAP_EVERY EXISTS_TAC [`80`;`658`] THEN ASM_REWRITE_TAC[HT_EQMP_GUARD;LENGTH_APPEND;
    fst HT_TRIPLE_EXEC;HT_MATCH_EQUATION_LENGTH;HT_SETS_LENGTH;ht_eqmp_body;fst HT_ORIENT_EXEC]
  THEN CONV_TAC NUM_REDUCE_CONV);;
