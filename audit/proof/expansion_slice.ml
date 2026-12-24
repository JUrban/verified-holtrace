(* A specification may name only the definitions that give the target
   its meaning. A separately checked history may interleave additional
   fresh declarations in any order allowed by their dependencies. *)
needs "../proof/expansion_sound.ml";;

let ht_includes = new_definition
 `ht_includes full small <=>
    !name rhs. ht_origin small name = SOME rhs ==> ht_origin full name = SOME rhs`;;

let ht_interpret_origin_spec =
 `!env c rhs ty. ht_history env /\ ht_origin env c = SOME rhs ==>
    ht_interpret env (Var (ht_const c) ty) =
      INST (ht_bindings (typeof rhs) ty) (ht_delta (ht_interpret env) rhs)`;;

let HT_INTERPRET_ORIGIN = prove
 (ht_interpret_origin_spec,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_history;ht_origin;option_DISTINCT;ht_interpret] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `p2:term`)) THEN
    MP_TAC(SPECL [`rhs:term`;`a1:(string#term)list`;`ht_interpret a1`;`c:string`;`rhs:term`] HT_INSTALL_STABLE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ht_intro];DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ht_install;typeof];
    MP_TAC(SPECL [`rhs:term`;`a1:(string#term)list`;`ht_interpret a1`;`p1:string`;`p2:term`] HT_INSTALL_STABLE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[HT_HISTORY_ORIGIN;ht_intro];DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ht_install;term_INJ;HT_NAMESPACES;typeof] THEN ASM_MESON_TAC[]]);;

let HT_INTERPRET_USER = prove
 (`!env x ty. ht_history env ==> ht_interpret env (Var (ht_user x) ty) = Var (ht_user x) ty`,
  MESON_TAC[HT_INTERPRET;ht_expands;ht_values]);;

let HT_DELTA_AGREE = prove
 (`!t small full. ht_history small /\ ht_history full /\ ht_in_scope small t /\
    (!c rhs ty. ht_origin small c = SOME rhs ==>
      ht_interpret full (Var (ht_const c) ty) = ht_interpret small (Var (ht_const c) ty)) ==>
    ht_delta (ht_interpret full) t = ht_delta (ht_interpret small) t`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_in_scope;ht_delta;term_INJ] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[HT_INTERPRET_USER];ASM_MESON_TAC[HT_SPECIALIZES]];
    MESON_TAC[];MESON_TAC[]]);;

let ht_slice_eq_spec =
 `!small full. ht_history small /\ ht_history full /\ ht_includes full small ==>
    !t. ht_in_scope small t ==> ht_delta (ht_interpret full) t = ht_delta (ht_interpret small) t`;;

let HT_SLICE_EQ = prove
 (ht_slice_eq_spec,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_DELTA_AGREE THEN
    ASM_REWRITE_TAC[ht_origin;option_DISTINCT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_DELTA_AGREE THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_history;ht_intro] o
    check (fun h -> concl h = `ht_history (CONS (p1,p2) a1)`)) THEN
  SUBGOAL_THEN `ht_includes full a1` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_includes;HT_OLD_ORIGIN];ALL_TAC] THEN
  SUBGOAL_THEN `ht_in_scope a1 rhs` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_origin (CONS (p1,p2) a1) c = SOME rhs` THEN
    REWRITE_TAC[ht_origin] THEN COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN
    ASM_MESON_TAC[HT_HISTORY_ORIGIN];ALL_TAC] THEN
  MAP_EVERY (fun e ->
    MP_TAC(SPECL [e;`c:string`;`rhs:term`;`ty:type`] HT_INTERPRET_ORIGIN) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ht_includes];DISCH_THEN SUBST1_TAC])
   [`full:(string#term)list`;`CONS (p1,p2) a1:(string#term)list`] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ht_interpret] THEN ASM_MESON_TAC[HT_INSTALL_STABLE]);;

let HT_SLICE_CONSERVATIVE = prove
 (`!small full p. ht_history small /\ ht_in_scope small p /\
     ht_includes full small /\ ht_proves full [] p ==>
     ([] |- ht_delta (ht_interpret small) p) /\ ([] |= ht_delta (ht_interpret small) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_PROVES_FORMED) THEN
  MP_TAC(SPECL [`small:(string#term)list`;`full:(string#term)list`] HT_SLICE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun h ->
    FIRST_ASSUM (MP_TAC o MATCH_MP HT_CONSERVATIVE) THEN ASM_SIMP_TAC[h]));;

let HT_SLICE_CHECK = prove
 (`!bs small full p. ht_history small /\ ht_in_scope small p /\ ht_includes full small /\
    ht_opaque_check bs = SOME(full,[],p) ==>
    ([] |- ht_delta (ht_interpret small) p) /\ ([] |= ht_delta (ht_interpret small) p)`,
  MESON_TAC[HT_SLICE_CONSERVATIVE;HT_OPAQUE_SOUND]);;

let HT_INCLUDES_SUFFIX = prove
 (`!extra small. ht_history (APPEND extra small) ==> ht_includes (APPEND extra small) small`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;APPEND;ht_history;ht_includes] THEN
  MESON_TAC[HT_OLD_ORIGIN;ht_intro]);;
