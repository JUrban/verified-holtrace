(* The parameter order and correspondence of the interned spine with
   the descriptor are separate checks. No variable-set premise. *)
needs "../../proof/acover_loop.ml";;

let HT_AC_VARIABLES = prove
 (`!vs. ht_tyvars (ht_tyargs (MAP Tyvar vs)) = vs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_tyargs;ht_tyvars;APPEND]);;

let ht_ac_closed = new_definition
 `ht_ac_closed vs p <=>
    ht_closed_rhs p /\ ALL (\x. MEM x vs) (ht_tmvars p) /\ ALL (\v. MEM v (ht_tmvars p)) vs`;;

let HT_AC_PARAMETERS = prove
 (`!vs p. ht_ordered_names vs /\ ht_ac_closed vs p ==>
    ht_parameters vs p /\ ht_closed_rhs p`,
  REWRITE_TAC[ht_parameters;ht_ac_closed] THEN MESON_TAC[]);;

let ht_ac_entry = new_definition
 `ht_ac_entry pc base nb tb mb names types nodes tm ra i s <=>
    ht_ac_site pc base nb tb mb names types nodes s /\
    read RIP s = word pc /\ read RSP s = word_add base (word 40) /\
    read (memory :> bytes64 (word_add base (word 40))) s = ra /\
    read RDI s = tb /\ read RSI s = mb /\ read RDX s = nb /\ read RCX s = i /\ read R8 s = tm`;;

let ht_ac_wrap_spec =
 `!pc base nb tb mb names types nodes tm len ra i vs p.
    types (val i) (ht_tyargs (MAP Tyvar vs)) /\ nodes (val tm) p ==>
    ensures x86
     (\s. ht_ac_entry pc base nb tb mb names types nodes tm ra i s /\ read R12 s = len)
     (\s. ht_ac_live pc base nb tb mb names types nodes tm len ra s /\
          read RIP s = word(pc+54) /\ read RSP s = word_add base (word 8) /\ read R12 s = i /\
          ht_ac_flag (ht_closed_rhs p /\ ALL (\x. MEM x vs) (ht_tmvars p)) s)
     (ht_ac_frame base 3145768)`;;

let HT_AC_WRAP = prove
 (ht_ac_wrap_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_ac_entry] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AC_READ) THEN
  MP_TAC(SPEC_ALL HT_AC_OPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_AC_OPEN_FRAME)) THEN
  SUBGOAL_THEN `ht_ac_live pc base nb tb mb names types nodes tm len ra t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_ac_live] THEN MATCH_MP_TAC HT_AC_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_ac_facts `t:x86state` THEN
  MP_TAC(REWRITE_RULE[HT_SEALED_RHS;HT_AC_VARIABLES]
    (SPECL (`pc+242`::tl ht_ac_params @ [`i:int64`;`tm:int64`;`p:term`;
      `ht_tyargs (MAP Tyvar vs)`;`word(pc+14):int64`]) HT_SEAL_ANY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) (STRIP_ASSUME_TAC o MATCH_MP HT_AC_VISIT_FRAME)) THEN
  ht_ac_restore `t:x86state` `u:x86state` THEN ht_ac_facts `u:x86state` THEN
  HT_CHAIN_TAC(SPEC `pc:num` HT_AC_JOIN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP (SPEC `base:int64` HT_AC_JUMP_FRAME))) THEN
  ht_ac_restore `u:x86state` `v:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ac_flag] THEN
  MATCH_MP_TAC HT_AC_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AC_WIDEN THEN MATCH_MP_TAC HT_AC_TRANS THEN
  EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_acover_spec =
 `!pc base nb tb mb names types nodes tm ra i vs p.
    types (val i) (ht_tyargs (MAP Tyvar vs)) /\ nodes (val tm) p ==>
    ensures x86
     (ht_ac_entry pc base nb tb mb names types nodes tm ra i)
     (\s. read RIP s = ra /\ read RSP s = word_add base (word 48) /\ ht_ac_flag (ht_ac_closed vs p) s)
     (\s t. ht_claim_regs s t /\ ht_protected [(ht_visit_area base,3145768)] s t)`;;

let HT_ACOVER_MACHINE = prove
 (ht_acover_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  ABBREV_TAC `len = read R12 s` THEN
  MP_TAC(SPEC_ALL HT_AC_WRAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i:int64`;`ht_closed_rhs p /\ ALL (\x. MEM x vs) (ht_tmvars p)`]
    (REWRITE_RULE[ht_ac_scan] (SPEC_ALL HT_AC_SCAN))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ac_stop]) ASSUME_TAC) THEN
  ht_ac_restore `t:x86state` `u:x86state` THEN ht_ac_facts `u:x86state` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`base:int64`;`len:int64`;`ra:int64`;`read RAX u`] HT_AC_RETURN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP (SPEC `base:int64` HT_AC_FINISH_FRAME))) THEN
  SUBGOAL_THEN `ht_ac_frame base 3145768 s v` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ac_frame]) THENL
   [MATCH_MP_TAC HT_AC_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AC_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_SIMP_TAC[HT_AC_WIDEN];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_ac_flag;CONJ_ASSOC]) THEN
  ASM_REWRITE_TAC[ht_ac_flag;ht_ac_closed;ht_claim_regs;CONJ_ASSOC]);;
