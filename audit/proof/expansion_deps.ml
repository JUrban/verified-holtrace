(* Distinct assumptions may coincide after expansion. Deduction can
   then remove more assumptions than at the surface. Track just the
   dependencies of the pure derivation, up to alpha conversion. *)
needs "../proof/expansion_subst.ml";;

let ht_represents = new_definition
 `ht_represents d p q <=>
    ht_localize p [] = ht_lreplace (ht_dimage d) (ht_localize q [])`;;

let ht_deps = new_definition
 `ht_deps d a h <=>
    !p. MEM p a ==> ?q. MEM q h /\ ht_represents d p q`;;

let ht_lifted = new_definition
 `ht_lifted d h p <=> ?a b. (a |- b) /\ ht_deps d a h /\ ht_represents d b p`;;

let ht_expanded = new_definition
 `ht_expanded d h p <=> ?a. (a |- ht_delta d p) /\ ht_deps d a h`;;

let HT_REPRESENTS = prove
 (`!env d p q. ht_values env d /\ ht_in_scope env q ==>
    (ht_represents d p q <=> ACONV p (ht_delta d q))`,
  REWRITE_TAC[ht_represents;GSYM HT_LOCAL_ACONV] THEN MESON_TAC[HT_DELTA_LOCAL]);;

let HT_REPRESENTS_DELTA = prove
 (`!env d p. ht_values env d /\ ht_in_scope env p ==> ht_represents d (ht_delta d p) p`,
  REWRITE_TAC[ht_represents] THEN MESON_TAC[HT_DELTA_LOCAL]);;

let HT_REPRESENTS_ALPHA = prove
 (`!d p q r. ht_represents d p q /\ ACONV q r ==> ht_represents d p r`,
  REWRITE_TAC[ht_represents;GSYM HT_LOCAL_ACONV] THEN MESON_TAC[]);;

let HT_DEPS_NIL = prove
 (`(!d h. ht_deps d [] h) /\ (!d a. ht_deps d a [] <=> a = [])`,
  REWRITE_TAC[ht_deps;MEM] THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[MEM;NOT_CONS_NIL] THEN MESON_TAC[]);;

let HT_DEPS_UNION = prove
 (`!d a b h k. ht_deps d a h /\ ht_deps d b k ==>
    ht_deps d (TERM_UNION a b) (TERM_UNION h k)`,
  REWRITE_TAC[ht_deps] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:term` THEN
  DISCH_THEN (ASSUME_TAC o MATCH_MP TERM_UNION_NONEW) THEN
  SUBGOAL_THEN `?q. (MEM q h \/ MEM q k) /\ ht_represents d p q` (X_CHOOSE_THEN `q:term` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`h:term list`;`k:term list`;`q:term`] TERM_UNION_THM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[HT_REPRESENTS_ALPHA]]);;

let HT_DEPS_DELETE = prove
 (`!d a h p q. ht_deps d a h /\ ht_represents d p q ==>
    ht_deps d (FILTER ((~) o ACONV p) a) (FILTER ((~) o ACONV q) h)`,
  REWRITE_TAC[ht_deps;MEM_FILTER;o_THM;ht_represents;GSYM HT_LOCAL_ACONV] THEN MESON_TAC[]);;

let HT_DEPS_MAP = prove
 (`!d a h f g. ht_deps d a h /\
    (!p q. MEM q h /\ ht_represents d p q ==> ht_represents d (f p) (g q)) ==>
    ht_deps d (MAP f a) (MAP g h)`,
  REWRITE_TAC[ht_deps;MEM_MAP] THEN MESON_TAC[]);;

let HT_REPRESENTS_INST = prove
 (`!env d p q a. ht_expands env d /\ ht_in_scope env q /\ ht_represents d p q ==>
    ht_represents d (INST a p) (INST a q)`,
  REWRITE_TAC[ht_represents;HT_LOCAL_INST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:(string#term)list`;`d:term->term`;`q:term`;`a:(type#type)list`] HT_DELTA_INST) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_expands] o
       check (fun h -> fst(strip_comb(concl h)) = `ht_expands`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DELTA_LOCAL]);;

let HT_REPRESENTS_SUBST = prove
 (`!env d p q il. ht_values env d /\ ht_sub_ok env il /\ ht_in_scope env q /\
     ht_represents d p q ==> ht_represents d (VSUBST (ht_dsub d il) p) (VSUBST il q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:(string#term)list`;`d:term->term`;`il:(term#term)list`;`q:term`] HT_DELTA_SUBST) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_represents]) THEN
  ASM_REWRITE_TAC[ht_represents;HT_LOCAL_VSUBST] THEN
  ASM_MESON_TAC[HT_DELTA_LOCAL]);;

let HT_DEPS_ABS = prove
 (`!env d x ty a h. ht_values env d /\ ALL (ht_in_scope env) h /\
    ht_deps d a h /\ ~EX (VFREE_IN (Var x ty)) h ==> ~EX (VFREE_IN (Var x ty)) a`,
  REWRITE_TAC[ht_deps;GSYM EX_MEM;GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `p:term` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?q. MEM q h /\ ht_represents d p q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ACONV p (ht_delta d q)` MP_TAC THENL
   [ASM_MESON_TAC[HT_REPRESENTS];
    REWRITE_TAC[GSYM HT_LOCAL_ACONV] THEN DISCH_THEN (fun h ->
      MP_TAC(REWRITE_RULE[GSYM (REWRITE_RULE[MEM] (SPECL [`p:term`;`[]:term list`;
        `x:string`;`ty:type`] HT_LOCAL_FREE));h] (ASSUME `VFREE_IN (Var x ty) p`))) THEN
    REWRITE_TAC[HT_LOCAL_FREE;MEM] THEN ASM_MESON_TAC[HT_DELTA_FREE]]);;

let HT_PURE_ALPHA = prove
 (`!a p q. (a |- p) /\ ACONV p q /\ ht_wt q ==> (a |- q)`,
  REWRITE_TAC[HT_WT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[]:term list`;`a:term list`;`q:term`;`q:term`;`p:term`]
    (el 6 (CONJUNCTS prove_RULES))) THEN
  ASM_SIMP_TAC[TERM_UNION;CONJUNCT1 prove_RULES] THEN ASM_MESON_TAC[HT_LOCAL_ACONV]);;

let HT_DEPS_MATCH = prove
 (`!d a h p k q. ht_deps d a h /\ ht_matches (h,p) (k,q) ==> ht_deps d a k`,
  REWRITE_TAC[ht_deps;ht_matches;GSYM ALL_MEM;GSYM EX_MEM] THEN
  MESON_TAC[HT_REPRESENTS_ALPHA]);;

let HT_LIFTED_MATCH = prove
 (`!env d h p k q. ht_values env d /\ ht_in_scope env q /\
     ht_lifted d h p /\ ht_matches (h,p) (k,q) ==> ht_expanded d k q`,
  REWRITE_TAC[ht_lifted;ht_expanded] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `a:term list` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_PURE_ALPHA THEN EXISTS_TAC `b:term` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_matches;ALL]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HT_REPRESENTS_ALPHA;HT_REPRESENTS];
                    ASM_MESON_TAC[HT_DELTA_TYPE]];
    ASM_MESON_TAC[HT_DEPS_MATCH]]);;

let HT_EXPANDED_LIFT = prove
 (`!env d a h p. ht_values env d /\ ht_in_scope env p /\
    (a |- ht_delta d p) /\ ht_deps d a h ==> ht_lifted d h p`,
  REWRITE_TAC[ht_lifted] THEN MESON_TAC[HT_REPRESENTS_DELTA]);;
