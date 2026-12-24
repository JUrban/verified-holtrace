(* The successful branch preserves not only memory but each of the
   registers that carries the meaning of the allocated type IDs. *)
needs "../../proof/ainstall_types.ml";;

let HT_AL_SAME = prove
 (`!pc stack ra ctx ds tms prior rs p q pin pins mark cap s t.
    ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
    ht_ck_branch s t ==>
    ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_AL_LIVE THEN
  MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs] o MATCH_MP HT_AL_GATE_FRAME) THEN
  ASM_REWRITE_TAC[ht_al_clear;ht_pins_clear;GSYM ALLPAIRS_MEM;MEM;ALL;
                  ht_al_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_AL_PASS = prove
 (`!layout prior old tys tms a buf i zs name absn repn vs j idx ty s t.
    ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s /\
    ht_ck_branch s t ==>
    ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty t`,
  REWRITE_TAC[ht_al_built] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs] o MATCH_MP HT_AL_GATE_FRAME) THEN
  SUBGOAL_THEN `ht_at_ids prior idx (MAP Tyvar vs) ty t = ht_at_ids prior idx (MAP Tyvar vs) ty s`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[ht_at_ids;ht_asc_ids];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [`[(word_add a (word i):int64,LENGTH(zs:byte list));(buf:int64,16*LENGTH(ht_aj_fields name absn repn vs))]`;
      `[]:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS;ALL;ht_protected;READ_COMPONENT_COMPOSE];
    ASM_CASES_TAC `read RAX s = word 0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `s:x86state` THEN
    FIRST_X_ASSUM (MP_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let ht_al_pass_spec =
 `!pc stack ra ctx layout ds tys tms prior old rs p q pin pins mark cap
    a buf i zs name absn repn vs j idx ty.
    ensures x86
     (\s. read RIP s = word(pc+15) /\ read RSP s = stack /\ ~(read RAX s = word 0) /\
          ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
          ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s)
     (\s. read RIP s = word(pc+21) /\ read RSP s = stack /\ ~(read RAX s = word 0) /\
          ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
          ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s)
     ht_ck_branch`;;

let HT_AL_PASS_MACHINE = prove
 (ht_al_pass_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_live]) THEN
  MP_TAC(INST [`read RAX s`,`x0:int64`] (SPEC_ALL HT_AL_GO)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AL_GATE_FRAME) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AL_SAME;MATCH_MP_TAC HT_AL_PASS] THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_AL_GROWS = prove
 (`!rs more p q a i len n. i + len <= n /\
    ht_aw_grows rs more p q (word_add a (word i)) len ==>
    ht_aw_grows rs more p q a n`,
  REWRITE_TAC[ht_aw_grows;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;
