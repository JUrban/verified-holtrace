(* Store interpretations only at currently declared indices and names.
   A realized body must still hold after every compatible enlargement.
   This permits induction without rechecking the earlier bodies. *)
needs "../proof/mean.ml";;

let ht_keeps = new_definition
 `ht_keeps es (ops:num->(A ht_sort)list->A->bool) (c:string->A ht_sort->A) ops' c' <=>
    (!k. MEM k (MAP (\d. FST (SND d)) (ht_pops es)) ==> ops k = ops' k) /\
    (!n. MEM n (MAP FST (ht_psyms es)) ==> c n = c' n)`;;

let HT_KEEPS_LANGUAGE = prove
 (`!es (ops:num->(A ht_sort)list->A->bool) c ops' c'.
     ht_keeps es ops c ops' c' ==>
     (!k n. ht_parity es k n ==> ops k = ops' k) /\
     (!n a. ht_psymbol es n a ==> c n = c' n)`,
  REWRITE_TAC[ht_keeps;ht_parity;ht_psymbol;MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN
  MESON_TAC[]);;

let HT_KEEPS_REFL = prove
 (`!es (ops:num->(A ht_sort)list->A->bool) c. ht_keeps es ops c ops c`,
  REWRITE_TAC[ht_keeps]);;

let HT_KEEPS_TRANS = prove
 (`!es (ops:num->(A ht_sort)list->A->bool) c op1 c1 op2 c2.
      ht_keeps es ops c op1 c1 /\ ht_keeps es op1 c1 op2 c2 ==>
      ht_keeps es ops c op2 c2`,
  REWRITE_TAC[ht_keeps] THEN MESON_TAC[]);;

let HT_KEEPS_TAIL = prove
 (`!es e (ops:num->(A ht_sort)list->A->bool) c ops' c'.
      ht_keeps (CONS e es) ops c ops' c' ==> ht_keeps es ops c ops' c'`,
  REWRITE_TAC[ht_keeps;ht_pops;ht_psyms;MAP_APPEND;MEM_APPEND] THEN MESON_TAC[]);;

let HT_KEEPS_DEFINITION = prove
 (`!es n b t (ops:num->(A ht_sort)list->A->bool) c ops' c'.
    ht_keeps (CONS (HPDefine n b t) es) ops c ops' c' <=>
    ht_keeps es ops c ops' c' /\ c n = c' n`,
  REWRITE_TAC[ht_keeps;ht_pops;ht_psyms;MAP_APPEND;MEM_APPEND;ht_pschemes;
    ht_poperators;MAP;MEM;FST;SND] THEN MESON_TAC[]);;

let HT_KEEPS_SUBSET = prove
 (`!es n k a r vs b p (ops:num->(A ht_sort)list->A->bool) c ops' c'.
    ht_keeps (CONS (HPSubset n k a r vs b p) es) ops c ops' c' <=>
    ht_keeps es ops c ops' c' /\ ops k = ops' k /\ c a = c' a /\ c r = c' r`,
  REWRITE_TAC[ht_keeps;ht_pops;ht_psyms;MAP_APPEND;MEM_APPEND;ht_pschemes;
    ht_poperators;MAP;MEM;FST;SND] THEN MESON_TAC[]);;

let HT_KEEPS_BODY = prove
 (`!(u:ht_cosmos) es ops c ops' c' t b rho d v.
    ht_keeps es ops c ops' c' /\ ht_pgood es t b /\ ht_pclosed t /\
    ht_assigns u ops' c' rho d v ==>
    ht_veval u d v [] (ht_plain_view t) = ht_mean u ops c rho t /\
    ht_sortof ops' rho b = ht_sortof ops rho b`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_KEEPS_LANGUAGE) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `ht_mean (u:ht_cosmos) ops' c' rho t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`ops':num->(A ht_sort)list->A->bool`;
        `c':string->A ht_sort->A`] HT_MEAN_CLOSED) THEN ASM_MESON_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC (SPECL [`u:ht_cosmos`;
        `ht_parity es`;`ht_psymbol es`] HT_MEAN_DEPENDENCE) THEN ASM_REWRITE_TAC[]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP]
      (SPEC `ht_parity es` HT_SORT_PRESERVE)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_TYPE_ALLOWED]]);;

let HT_ASSIGN_FUNCTION = prove
 (`!(u:ht_cosmos) g. ht_universe_ok u ==>
    ?f. (!s. f s IN ht_domain u s) /\
        (!a b. g (ht_domain u a) (ht_domain u b) IN ht_domain u (HFunS a b)
               ==> f (HFunS a b) = g (ht_domain u a) (ht_domain u b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!s. ?z. z IN ht_domain (u:ht_cosmos) s /\
    !a b. s = HFunS a b /\ g (ht_domain u a) (ht_domain u b) IN ht_domain u s
          ==> z = g (ht_domain u a) (ht_domain u b)` MP_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC
     `?a b. s = HFunS a b /\ g (ht_domain (u:ht_cosmos) a) (ht_domain u b) IN ht_domain u s` THENL
     [FIRST_X_ASSUM (X_CHOOSE_THEN `a:A ht_sort` (X_CHOOSE_THEN `b:A ht_sort` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `g (ht_domain (u:ht_cosmos) a) (ht_domain u b):A` THEN
      ASM_REWRITE_TAC[injectivity "ht_sort"] THEN ASM_MESON_TAC[];
      EXISTS_TAC `ht_pick (u:ht_cosmos) s` THEN ASM_SIMP_TAC[HT_PICK] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]]);;

let HT_ASSIGN_MAPS = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
    ?f g. (!s. f s IN ht_domain u s) /\ (!s. g s IN ht_domain u s) /\
          (!a b. ht_domain u b SUBSET ht_domain u a ==>
             f (HFunS a b) = ht_uabs u (ht_domain u a) (ht_domain u b) /\
             g (HFunS b a) = ht_urep u (ht_domain u b))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_uabs (u:ht_cosmos)`] HT_ASSIGN_FUNCTION) THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`\s t:A->bool. ht_urep (u:ht_cosmos) s`] HT_ASSIGN_FUNCTION) THEN
  ASM_REWRITE_TAC[ht_domain] THEN
  DISCH_THEN (X_CHOOSE_THEN `g:A ht_sort->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN (X_CHOOSE_THEN `f:A ht_sort->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:A ht_sort->A`;`g:A ht_sort->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_domain (u:ht_cosmos) a`;
                  `ht_domain (u:ht_cosmos) b`] HT_SUBSET_MAPS) THEN
  ASM_SIMP_TAC[HT_DOMAIN_SMALL] THEN ASM_MESON_TAC[]);;

let ht_installs = new_definition
 `ht_installs (u:ht_cosmos) es ops c e <=>
    !ops' c' rho d v. ht_keeps (CONS e es) ops c ops' c' /\
      ht_assigns u ops' c' rho d v ==> ht_uentry u d v e`;;

let HT_INSTALL_DEFINE = prove
 (`!(u:ht_cosmos) ops c axioms es n b t.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_pupdate axioms es (HPDefine n b t) ==>
    ?ops' c'. ht_sort_values u c' /\ ht_keeps es ops c ops' c' /\
              ht_installs u es ops' c' (HPDefine n b t)`,
  REWRITE_TAC[ht_pupdate] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;`es:ht_plain_entry list`;`t:ht_plain_tm`;`b:ht_plain_type`] HT_DEFINE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `f:A ht_sort->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c1 = (n:string |-> f:A ht_sort->A) c` THEN
  SUBGOAL_THEN `ht_keeps es ops (c:string->A ht_sort->A) ops c1` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN REWRITE_TAC[ht_keeps;VALMOD] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_psym_fresh]) THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ops:num->(A ht_sort)list->A->bool`;`c1:string->A ht_sort->A`] THEN
  ASM_REWRITE_TAC[ht_installs;HT_KEEPS_DEFINITION;ht_uentry] THEN CONJ_TAC THENL
   [EXPAND_TAC "c1" THEN REWRITE_TAC[ht_sort_values;VALMOD] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[ht_sort_values];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`es:ht_plain_entry list`;
   `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`;
   `ops':num->(A ht_sort)list->A->bool`;`c':string->A ht_sort->A`;`t:ht_plain_tm`;
   `b:ht_plain_type`;`rho:string->A ht_sort`;`d:ht_plain_type->A->bool`;
   `v:string#ht_plain_type->A`] HT_KEEPS_BODY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_KEEPS_TRANS];ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM (MP_TAC o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[ht_assigns]) THEN
  DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [GSYM th]) THEN
  EXPAND_TAC "c1" THEN ASM_REWRITE_TAC[VALMOD]);;

let HT_INSTALL_SUBSET_AT = prove
 (`!(u:ht_cosmos) es ops c ops' c' n k a r vs b p rho d v.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_pgood es p (HFunT b HBoolT) /\
    ht_pclosed p /\ ht_keeps es ops c ops' c' /\ ht_assigns u ops' c' rho d v /\
    ops' k (MAP rho vs) = ht_pred_domain u ops c b p rho /\
    ht_usmall u (ht_pred_domain u ops c b p rho) /\
    (!x y. ht_domain u y SUBSET ht_domain u x ==>
             c' a (HFunS x y) = ht_uabs u (ht_domain u x) (ht_domain u y) /\
             c' r (HFunS y x) = ht_urep u (ht_domain u y))
    ==> ht_uentry u d v (HPSubset n k a r vs b p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`es:ht_plain_entry list`;
   `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`;
   `ops':num->(A ht_sort)list->A->bool`;`c':string->A ht_sort->A`;`p:ht_plain_tm`;
   `HFunT b HBoolT`;`rho:string->A ht_sort`;`d:ht_plain_type->A->bool`;
   `v:string#ht_plain_type->A`] HT_KEEPS_BODY) THEN
  ASM_REWRITE_TAC[ht_sortof;injectivity "ht_sort"] THEN STRIP_TAC THEN
  UNDISCH_THEN `ht_assigns (u:ht_cosmos) ops' c' rho d v`
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_assigns]) THEN
  REWRITE_TAC[ht_uentry;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[o_THM;ht_sortof;HT_SORT_VARS] THEN
  CONJ_TAC THENL
   [MP_TAC (SPECL [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;`rho:string->A ht_sort`;`ht_parity es`;
      `ht_psymbol es`;`p:ht_plain_tm`;`HFunT b HBoolT`] HT_MEAN_TYPED) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_pgood]) THEN ASM_REWRITE_TAC[ht_sortof;ht_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_domain u (HAppS k (ht_pred_domain (u:ht_cosmos) ops c b p rho) (MAP rho vs)) =
                ht_pred_domain u ops c b p rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_domain];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ht_pred_domain];ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPECL [`ht_sortof (ops:num->(A ht_sort)list->A->bool) rho b`;
     `HAppS k (ht_pred_domain (u:ht_cosmos) ops c b p rho) (MAP rho vs)`]) THEN
  FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [th]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ht_pred_domain;ht_usubset;SUBSET;IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let HT_INSTALL_SUBSET = prove
 (`!(u:ht_cosmos) ops c axioms es n k a r vs b p.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_models u (ht_valuations u ops c) axioms es /\
    ht_pupdate axioms es (HPSubset n k a r vs b p) ==>
    ?ops' c'. ht_sort_values u c' /\ ht_keeps es ops c ops' c' /\
              ht_installs u es ops' c' (HPSubset n k a r vs b p)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    MP_TAC (MATCH_MP HT_DEFINE_OPERATOR th) THEN STRIP_ASSUME_TAC th) THEN
  DISCH_THEN (X_CHOOSE_THEN `h:(A ht_sort)list->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (X_CHOOSE_THEN `f:A ht_sort->A` (X_CHOOSE_THEN `g:A ht_sort->A` STRIP_ASSUME_TAC)
    o MATCH_MP HT_ASSIGN_MAPS) THEN
  ABBREV_TAC `op1 = (k:num |-> h:(A ht_sort)list->A->bool) ops` THEN
  ABBREV_TAC `c1 = (a:string |-> f:A ht_sort->A) ((r:string |-> g:A ht_sort->A) c)` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_pupdate;ht_psym_fresh;ht_pop_fresh]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `ht_keeps es ops (c:string->A ht_sort->A) op1 c1` ASSUME_TAC THENL
   [EXPAND_TAC "op1" THEN EXPAND_TAC "c1" THEN REWRITE_TAC[ht_keeps;VALMOD] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`op1:num->(A ht_sort)list->A->bool`;`c1:string->A ht_sort->A`] THEN
  ASM_REWRITE_TAC[ht_installs;HT_KEEPS_SUBSET] THEN CONJ_TAC THENL
   [EXPAND_TAC "c1" THEN REWRITE_TAC[ht_sort_values;VALMOD] THEN
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[ht_sort_values];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`es:ht_plain_entry list`;
   `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`;
   `ops':num->(A ht_sort)list->A->bool`;`c':string->A ht_sort->A`;`n:string`;
   `k:num`;`a:string`;`r:string`;`vs:string list`;`b:ht_plain_type`;`p:ht_plain_tm`;
   `rho:string->A ht_sort`] HT_INSTALL_SUBSET_AT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_KEEPS_TRANS];
    UNDISCH_THEN `(op1:num->(A ht_sort)list->A->bool) k = ops' k` (SUBST1_TAC o SYM) THEN
    EXPAND_TAC "op1" THEN ASM_REWRITE_TAC[VALMOD];
    GEN_REWRITE_TAC RAND_CONV [GSYM (ASSUME
      `!rho:string->A ht_sort. h (MAP rho vs) = ht_pred_domain (u:ht_cosmos) ops c b p rho`)] THEN
    ASM_REWRITE_TAC[];
    UNDISCH_THEN `(c1:string->A ht_sort->A) a = c' a` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `(c1:string->A ht_sort->A) r = c' r` (SUBST1_TAC o SYM) THEN
    EXPAND_TAC "c1" THEN ASM_REWRITE_TAC[VALMOD] THEN ASM_MESON_TAC[]]);;

let HT_INSTALL_UPDATE = prove
 (`!(u:ht_cosmos) ops c axioms es e.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_models u (ht_valuations u ops c) axioms es /\
    ht_pupdate axioms es e ==>
    ?ops' c'. ht_sort_values u c' /\ ht_keeps es ops c ops' c' /\
              ht_installs u es ops' c' e`,
  MAP_EVERY X_GEN_TAC [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;`axioms:ht_plain_tm->bool`;`es:ht_plain_entry list`] THEN
  MATCH_MP_TAC ht_plain_entry_INDUCT THEN CONJ_TAC THENL
   [MESON_TAC[HT_INSTALL_DEFINE];MESON_TAC[HT_INSTALL_SUBSET]]);;
