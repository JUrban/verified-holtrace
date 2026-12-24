(* The lookup can enumerate previously unnamed canonical IDs in the
   physical graph. Hide these witnesses on return, retaining the
   caller's original graph together with the new parameter type. *)
needs "../../proof/avector_calls.ml";;

let ht_av_answer = new_definition
 `ht_av_answer layout prior old tys tms vs stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ht_ordered_names vs /\
     ht_known (ht_add_graph prior (val(read RAX s)) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)`;;

let ht_av_build_spec =
 `!pc stack ra arr layout prior old tys tms types vs (zs:(num#type)list).
    ht_chn_site layout (pc+27) stack /\ ht_chn_room layout stack arr (LENGTH vs) /\
    ht_ordered_names vs /\ (!j ty. prior j ty ==> types j ty) /\
    MAP SND zs = MAP Tyvar vs /\ ALL (\p. types (FST p) (SND p)) zs ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word(pc+21) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 1 /\
          read RBX s = FST layout /\ read RBP s = arr /\ read R11 s = word(LENGTH vs) /\ read RCX s = word 0 /\
          ht_known types old layout tys tms s /\ ht_arena arr (MAP (\p. word(FST p)) (REVERSE zs)) s)
     (ht_av_answer layout prior old tys tms vs stack ra)
     (ht_chn_frame layout stack)`;;

let HT_AV_BUILD = prove
 (ht_av_build_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[LENGTH_MAP] o AP_TERM `LENGTH:type list->num`) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_AV_CHAIN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs] o MATCH_MP HT_AV_SKIP_KEEP)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AV_CHAIN_BYTES) THEN
  MP_TAC(INST [`pc+27`,`pc:num`;`zs:(num#type)list`,`xs:(num#type)list`;
    `types:num->type->bool`,`prior:num->type->bool`;`tys:type list`,`us:type list`;
    `tms:term list`,`vs:term list`] (SPEC_ALL HT_TYARGS_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[ht_chn_input] THEN ASM_REWRITE_TAC[HT_TP_ALL_REVERSE;LENGTH_REVERSE] THEN
    SUBGOAL_THEN `ht_known types old layout tys tms t` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_arena;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_arena;bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    ((fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) o REWRITE_RULE[ht_chn_answer]) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_av_answer] THEN
  SUBGOAL_THEN `ht_chn_frame layout stack s u` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_chn_frame;ht_chn_regs;ht_protected;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_chn_frame;ht_chn_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `MAP SND (zs:(num#type)list) = MAP Tyvar vs`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_VA_LOWER THEN EXISTS_TAC `types:num->type->bool` THEN
  ASM_REWRITE_TAC[]);;

let ht_av_recall t =
  MP_TAC(INST [t,`t:x86state`] (SPEC_ALL HT_AV_KEEP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_av_env])];;

let ht_av_drop t off =
  HT_CHAIN_TAC(REWRITE_RULE[] (SPECL [`pc:num`;`stack:int64`;`ra:int64`;off] HT_AV_DROP)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_AV_SKIP_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_av_answer] THEN
  MATCH_MP_TAC HT_AV_WIDEN THEN ht_av_after t;;

let ht_avector_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row.
    ht_av_site pc stack arr layout a xs row (LENGTH vs) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read RBP s = arr /\ read R12 s = word(LENGTH vs) /\ read R13 s = row /\
          ht_known prior old layout tys tms s /\ ht_ds_rows a xs vs row s)
     (ht_av_answer layout prior old tys tms vs stack ra)
     (ht_av_exit layout stack arr (LENGTH vs))`;;

let HT_AVECTOR_MACHINE = prove
 (ht_avector_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_AV_HEAD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_av_env];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ht_av_restore) THEN
  SUBGOAL_THEN `ht_av_env pc stack ra layout prior old tys tms a xs vs row s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_av_env];ALL_TAC] THEN
  ht_av_recall `t:x86state` THEN
  ASM_CASES_TAC `ht_ordered_names vs` THENL [ALL_TAC;ht_av_drop `t:x86state` `11`] THEN
  MP_TAC(SPEC_ALL HT_AV_LOOKUP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_av_env];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `types:num->type->bool` (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) o
      REWRITE_RULE[ht_va_output]) ht_av_restore) THEN
  SUBGOAL_THEN `ht_av_frame stack arr (LENGTH(vs:string list)) s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AV_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_av_recall `u:x86state` THEN
  FIRST_ASSUM (DISJ_CASES_THEN ASSUME_TAC o REWRITE_RULE[ht_va_bad;APPEND_NIL;
    WORD_RULE `word_add (word_sub x y) y = x`] o GEN_REWRITE_RULE I [ht_va_result]) THENL
   [FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC) THEN ht_av_drop `u:x86state` `21`;ALL_TAC] THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `zs:(num#type)list` STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM] o check (is_conj o concl)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_av_site]) THEN
  MP_TAC(SPEC_ALL HT_AV_BUILD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AV_TAIL THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
