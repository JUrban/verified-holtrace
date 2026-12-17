(* Simultaneous term substitution on projections. Bound occurrences keep
   their indices. Every image supplied by the caller is projected at top
   level, so no lifting is necessary beneath additional abstractions. *)
needs "../proof/local.ml";;

let ht_lreplace_ref = new_recursive_definition ht_local_ref_RECURSION
 `(ht_lreplace_ref f (HFree t) = f t) /\
  (ht_lreplace_ref f (HBound k) = HLeaf(HBound k))`;;

let ht_lreplace = new_recursive_definition ht_local_RECURSION
 `(ht_lreplace f (HLeaf r) = ht_lreplace_ref f r) /\
  (ht_lreplace f (HEq ty) = HEq ty) /\
  (ht_lreplace f (HSel ty) = HSel ty) /\
  (ht_lreplace f (HApp x y) = HApp (ht_lreplace f x) (ht_lreplace f y)) /\
  (ht_lreplace f (HLam ty body) = HLam ty (ht_lreplace f body))`;;

let ht_limage = new_definition
 `ht_limage il v = ht_localize (REV_ASSOCD v il v) []`;;

let HT_LOCAL_VAR_ONLY = prove
 (`!t env v. ht_occurs (ht_localize t env) v ==> ?x ty. v = Var x ty`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_localize;ht_occurs;HT_REF_FREE] THEN
  MESON_TAC[]);;

let ht_replace_close_spec =
 `!t v w f g k.
    g v = HLeaf (HFree w) /\
    (!u. ht_occurs t u /\ ~(u = v) ==> g u = f u /\ ~ht_occurs (f u) w)
    ==> ht_close w k (ht_lreplace g t) = ht_lreplace f (ht_close v k t)`;;

let HT_REPLACE_CLOSE = prove
 (ht_replace_close_spec,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs;ht_close;ht_lreplace;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_lreplace_ref;ht_close;ht_close_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ht_lreplace_ref;ht_close;ht_close_ref] THEN ASM_MESON_TAC[HT_CLOSE_UNUSED];
    MESON_TAC[];MESON_TAC[]]);;

let HT_REPLACE_UNDER = prove
 (`!t x ty z il jl.
    REV_ASSOCD (Var x ty) jl (Var x ty) = Var z ty /\
    (!u a. VFREE_IN (Var u a) t /\ ~(Var u a = Var x ty)
        ==> REV_ASSOCD (Var u a) jl (Var u a) = REV_ASSOCD (Var u a) il (Var u a) /\
            ~VFREE_IN (Var z ty) (REV_ASSOCD (Var u a) il (Var u a))) ==>
    ht_close (Var z ty) 0 (ht_lreplace (ht_limage jl) (ht_localize t [])) =
    ht_lreplace (ht_limage il) (ht_close (Var x ty) 0 (ht_localize t []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_REPLACE_CLOSE THEN
  ASM_REWRITE_TAC[ht_limage;ht_localize;ht_find_ref] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP HT_LOCAL_VAR_ONLY th) THEN ASSUME_TAC th) ASSUME_TAC) THEN
  ASM_MESON_TAC[HT_LOCAL_FREE;MEM]);;

let HT_NO_CAPTURE = prove
 (`!il t x ty y a.
    ~EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) il /\
    VFREE_IN (Var y a) t /\ ~(Var y a = Var x ty) ==>
    ~VFREE_IN (Var x ty) (REV_ASSOCD (Var y a) il (Var y a))`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;EX;REV_ASSOCD] THEN
  CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[VFREE_IN] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

let ht_local_vsubst_spec =
 `!t il. ht_localize (VSUBST il t) [] = ht_lreplace (ht_limage il) (ht_localize t [])`;;

let HT_LOCAL_VSUBST = prove
 (ht_local_vsubst_spec,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[VSUBST;HT_LOCAL_BIND;ht_lreplace;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_localize;ht_find_ref;ht_lreplace;ht_lreplace_ref;ht_limage];
    REWRITE_TAC[ht_localize;ht_lreplace];REWRITE_TAC[ht_localize;ht_lreplace];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_localize;ht_lreplace];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:string`;`ty:type`;`t:term`] THEN DISCH_TAC THEN
  X_GEN_TAC `il:(term#term)list` THEN LET_TAC THEN LET_TAC THEN COND_CASES_TAC THEN
  REPEAT LET_TAC THEN ASM_REWRITE_TAC[HT_LOCAL_BIND;ht_local_INJ] THEN
  (TRY (EXPAND_TAC "t'" THEN ASM_REWRITE_TAC[])) THEN MATCH_MP_TAC HT_REPLACE_UNDER THENL
   [SUBGOAL_THEN `~VFREE_IN (Var z ty) (VSUBST ilist' t)` (LABEL_TAC "fresh") THENL
     [MP_TAC(SPECL [`VSUBST ilist' t`;`x:string`;`ty:type`] VARIANT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    EXPAND_TAC "ilist''" THEN REWRITE_TAC[REV_ASSOCD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Var x ty = Var u a)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    REMOVE_THEN "fresh" MP_TAC THEN REWRITE_TAC[VFREE_IN_VSUBST;NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:string`;`a:type`]) THEN
    EXPAND_TAC "ilist'" THEN ASM_REWRITE_TAC[REV_ASSOCD_FILTER];
    CONJ_TAC THENL [EXPAND_TAC "ilist'" THEN REWRITE_TAC[REV_ASSOCD_FILTER];ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`ilist':(term#term)list`;`t:term`;`x:string`;`ty:type`;`u:string`;`a:type`]
         HT_NO_CAPTURE) THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "ilist'" THEN
    ASM_REWRITE_TAC[REV_ASSOCD_FILTER]]);;
