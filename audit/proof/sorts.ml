(* An interpretation of a type retains the constructor and arguments.
   This distinguishes, for example, a subset type from its representation
   even when their domains happen to be equal. An operator result carries
   its selected domain so that new operators can be installed without
   changing the meaning of any previously constructed argument. *)
needs "../proof/subset_model.ml";;

let ht_sort_INDUCT,ht_sort_RECURSION = define_type
 "ht_sort = HBoolS | HAtomS (A->bool) | HFunS ht_sort ht_sort
          | HAppS num (A->bool) (ht_sort list)";;

let ht_domain = new_recursive_definition ht_sort_RECURSION
 `(ht_domain (u:ht_cosmos) HBoolS = ht_ubool u) /\
  (!s. ht_domain u (HAtomS s) = if ht_usmall u s then s else ht_ubool u) /\
  (!a b. ht_domain u (HFunS a b) = ht_uspace u (ht_domain u a) (ht_domain u b)) /\
  (!k s ts. ht_domain u (HAppS k s ts) = if ht_usmall u s then s else ht_ubool u) /\
  (ht_domains u [] = []) /\
  (!a ts. ht_domains u (CONS a ts) = CONS (ht_domain u a) (ht_domains u ts))`;;

let HT_DOMAIN_SMALL = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==> !t. ht_usmall u (ht_domain u t)`,
  GEN_TAC THEN REWRITE_TAC[ht_universe_ok] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!t. ht_usmall (u:ht_cosmos) (ht_domain u t)) /\
                (!ts:(A ht_sort)list. T)` (ACCEPT_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC ht_sort_INDUCT THEN
  REWRITE_TAC[ht_domain] THEN REPEAT STRIP_TAC THEN
  TRY COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let ht_sortof = new_recursive_definition ht_plain_type_RECURSION
 `(ht_sortof (ops:num->(A ht_sort)list->A->bool) rho HBoolT = HBoolS) /\
  (!n. ht_sortof ops rho (HVarT n) = rho n) /\
  (!a b. ht_sortof ops rho (HFunT a b) = HFunS (ht_sortof ops rho a) (ht_sortof ops rho b)) /\
  (!k ts. ht_sortof ops rho (HAppT k ts) =
       HAppS k (ops k (ht_sortlist ops rho ts)) (ht_sortlist ops rho ts)) /\
  (ht_sortlist ops rho [] = []) /\
  (!a ts. ht_sortlist ops rho (CONS a ts) = CONS (ht_sortof ops rho a) (ht_sortlist ops rho ts))`;;

let HT_SORTLIST = prove
 (`!(ops:num->(A ht_sort)list->A->bool) rho ts.
     ht_sortlist ops rho ts = MAP (ht_sortof ops rho) ts`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_sortof;MAP]);;

let HT_SORT_SUBST = prove
 (`!(ops:num->(A ht_sort)list->A->bool) rho sub.
    (!t. ht_sortof ops rho (ht_plain_subst sub t) =
       ht_sortof ops (\x. ht_sortof ops rho (ht_plain_subst sub (HVarT x))) t) /\
    (!ts. ht_sortlist ops rho (ht_plain_substs sub ts) =
       ht_sortlist ops (\x. ht_sortof ops rho (ht_plain_subst sub (HVarT x))) ts)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_sortof;ht_plain_subst] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SORT_DEPENDENCE = prove
 (`!(ops:num->(A ht_sort)list->A->bool) rho tau.
    (!t. ht_sortof ops rho t = ht_sortof ops tau t <=>
         !x. MEM x (ht_plain_vars t) ==> rho x = tau x) /\
    (!ts. ht_sortlist ops rho ts = ht_sortlist ops tau ts <=>
         !x. MEM x (ht_plain_varlist ts) ==> rho x = tau x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_sortof;ht_plain_vars;MEM;MEM_APPEND;injectivity "ht_sort";CONS_11] THEN
  MESON_TAC[]);;

let HT_SORT_PRESERVE = prove
 (`!sigty (ops:num->(A ht_sort)list->A->bool) ops' rho.
    (!k n. sigty k n ==> ops k = ops' k) ==>
    !t. ht_plain_ok sigty t ==> ht_sortof ops rho t = ht_sortof ops' rho t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_ok_INDUCT THEN
  REWRITE_TAC[ht_sortof;HT_SORTLIST] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP (ht_sortof (ops:num->(A ht_sort)list->A->bool) rho) xs =
                MAP (ht_sortof ops' rho) xs` SUBST1_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN ASM_REWRITE_TAC[GSYM ALL_MEM]; ASM_MESON_TAC[]]);;

let HT_SORT_VARS = prove
 (`!(ops:num->(A ht_sort)list->A->bool) rho vs.
     ht_sortlist ops rho (MAP HVarT vs) = MAP rho vs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_sortof;MAP]);;
