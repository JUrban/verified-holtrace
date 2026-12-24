(* Build a pure term for each constant, in declaration order.
   Scheme variables are all determined by the instance type. *)
needs "../proof/expansion.ml";;

let ht_install = new_definition
 `ht_install d name rhs v =
    if v = Var (ht_const name) (typeof v) then
      INST (ht_bindings (typeof rhs) (typeof v)) (ht_delta d rhs)
    else d v`;;

let ht_interpret = new_recursive_definition list_RECURSION
 `(ht_interpret [] = (\v:term. v)) /\
  (ht_interpret (CONS p env) = ht_install (ht_interpret env) (FST p) (SND p))`;;

let HT_INSTALL_STABLE = prove
 (`!t env d name rhs. ht_fresh env name /\ ht_in_scope env t ==>
    ht_delta (ht_install d name rhs) t = ht_delta d t`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_delta;ht_in_scope;term_INJ] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ht_install;term_INJ;typeof] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HT_NAMESPACES] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[HT_ORIGIN_MEMBER;HT_SPECIALIZES;ht_fresh];
    MESON_TAC[];MESON_TAC[]]);;

let ht_install_instance_spec =
 `!env d name rhs ty.
    ht_expands env d /\ ht_intro env name rhs /\
    TYPE_SUBST (ht_bindings (typeof rhs) ty) (typeof rhs) = ty ==>
    ht_install d name rhs (Var (ht_const name) ty) has_type ty /\
    ht_scoped (ht_install d name rhs (Var (ht_const name) ty)) []`;;

let HT_INSTALL_INSTANCE = prove
 (ht_install_instance_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_expands;ht_intro;ht_install;typeof] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`rhs:term`;`env:(string#term)list`;`d:term->term`] HT_DELTA_TYPE) THEN
  MP_TAC(SPECL [`env:(string#term)list`;`d:term->term`;`rhs:term`] HT_DELTA_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[HT_WT;HT_CLOSED] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ht_bindings (typeof rhs) ty`;`ht_delta d rhs`] SEMANTICS_INST) THEN
  ASM_REWRITE_TAC[] THEN ITAUT_TAC);;

let HT_INSTALL_VALUES = prove
 (`!env d name rhs. ht_expands env d /\ ht_intro env name rhs ==>
    ht_values (CONS (name,rhs) env) (ht_install d name rhs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_values] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_install;term_INJ;typeof;HT_NAMESPACES] THEN
    ASM_MESON_TAC[ht_expands;ht_values];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:string`;`ty:type`] THEN ASM_CASES_TAC `name:string = c` THENL
   [FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[HT_SPECIALIZES;ht_origin;option_INJ] THEN DISCH_TAC THEN
    MATCH_MP_TAC HT_INSTALL_INSTANCE THEN EXISTS_TAC `env:(string#term)list` THEN
    ASM_REWRITE_TAC[HT_TYPE_INSTANCE] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[HT_SPECIALIZES;ht_origin;ht_install;term_INJ;typeof;HT_NAMESPACES] THEN
    ASM_MESON_TAC[ht_expands;ht_values;HT_SPECIALIZES]]);;

let ht_install_project_spec =
 `!env d name rhs a. ht_expands env d /\ ht_intro env name rhs ==>
    ht_localize (ht_install d name rhs (Var (ht_const name) (TYPE_SUBST a (typeof rhs)))) [] =
    ht_linst a (ht_localize (ht_delta d rhs) [])`;;

let HT_INSTALL_PROJECT = prove
 (ht_install_project_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_install;typeof;HT_LOCAL_INST;ht_intro;GSYM ALL_MEM] THEN STRIP_TAC THEN
  let lemma i = MP_TAC(SPECL [`env:(string#term)list`;`d:term->term`;`rhs:term`;i] HT_DELTA_INST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(SUBST1_TAC o SYM)] in
  lemma `a:(type#type)list` THEN lemma `ht_bindings (typeof rhs) (TYPE_SUBST a (typeof rhs))` THEN
  AP_TERM_TAC THEN MATCH_MP_TAC HT_TY_AGREE_LOCAL THEN
  MP_TAC(GEN_REWRITE_RULE I [HT_TYVARS_SUBST] (SPECL [`typeof rhs`;`a:(type#type)list`] HT_BINDINGS_COMPLETE)) THEN
  ASM_MESON_TAC[]);;

let HT_INSTALL_EXPANDS = prove
 (`!env d name rhs. ht_history env /\ ht_expands env d /\ ht_intro env name rhs ==>
    ht_expands (CONS (name,rhs) env) (ht_install d name rhs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_expands] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_INSTALL_VALUES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:string`;`r:term`;`a:(type#type)list`] THEN
  REWRITE_TAC[ht_origin] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
    ASM_MESON_TAC[HT_INSTALL_PROJECT;HT_INSTALL_STABLE;ht_intro];
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:term`;`env:(string#term)list`;`d:term->term`;`name:string`;`rhs:term`] HT_INSTALL_STABLE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ht_intro;HT_HISTORY_ORIGIN];DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ht_install;term_INJ;HT_NAMESPACES;typeof] THEN
    ASM_MESON_TAC[ht_expands]]);;

let HT_INTERPRET = prove
 (`!env. ht_history env ==> ht_expands env (ht_interpret env)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_history;ht_interpret] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_expands;ht_values;HT_SPECIALIZES;ht_origin;option_DISTINCT];
    MESON_TAC[HT_INSTALL_EXPANDS]]);;
