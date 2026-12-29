(* Type substitution changes free-variable keys and binder types while
   preserving all bound indices. Relate this map to Model's clash handler. *)
needs "../proof/local_subst.ml";;

let ht_vinst = define
 `ht_vinst i (Var x ty) = Var x (TYPE_SUBST i ty)`;;

let ht_inst_ref = new_recursive_definition ht_local_ref_RECURSION
 `(ht_inst_ref i (HBound k) = HBound k) /\
  (ht_inst_ref i (HFree v) = HFree (ht_vinst i v))`;;

let ht_linst = new_recursive_definition ht_local_RECURSION
 `(ht_linst i (HLeaf r) = HLeaf (ht_inst_ref i r)) /\
  (ht_linst i (HEq ty) = HEq (TYPE_SUBST i ty)) /\
  (ht_linst i (HSel ty) = HSel (TYPE_SUBST i ty)) /\
  (ht_linst i (HApp x y) = HApp (ht_linst i x) (ht_linst i y)) /\
  (ht_linst i (HLam ty body) = HLam (TYPE_SUBST i ty) (ht_linst i body))`;;

let HT_LINST_OCCURS = prove
 (`!t i w. ht_occurs (ht_linst i t) w <=> ?v. ht_occurs t v /\ ht_vinst i v = w`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_linst;ht_occurs] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_inst_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ] THEN MESON_TAC[];
    MESON_TAC[]]);;

let HT_CLOSE_OCCURS = prove
 (`!t v w k. ht_occurs (ht_close v k t) w <=> ~(w = v) /\ ht_occurs t w`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_close;ht_occurs] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_close_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[ht_local_ref_DISTINCT;ht_local_ref_INJ] THEN ASM_MESON_TAC[];
    MESON_TAC[];MESON_TAC[]]);;

let ht_no_merge = new_definition
 `ht_no_merge t v i <=>
    !u. ht_occurs t u /\ ht_vinst i u = ht_vinst i v ==> u = v`;;

let ht_inst_close_spec =
 `!t v i k. ht_no_merge t v i ==>
    ht_close (ht_vinst i v) k (ht_linst i t) = ht_linst i (ht_close v k t)`;;

let HT_INST_CLOSE = prove
 (ht_inst_close_spec,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_no_merge;ht_linst;ht_close;ht_occurs;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_inst_ref;ht_close_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ht_inst_ref] THEN ASM_MESON_TAC[];
    MESON_TAC[];MESON_TAC[]]);;

let ht_inst_ok = new_recursive_definition result_RECURSION
 `(ht_inst_ok e i t (Clash w) <=>
     ?u. ht_occurs t u /\ ht_vinst i u = w /\ ~(REV_ASSOCD w e u = u)) /\
  (ht_inst_ok e i t (Result s) <=>
     ht_localize s [] = ht_linst i t /\
     (!u. ht_occurs t u ==> REV_ASSOCD (ht_vinst i u) e u = u))`;;

let HT_INST_CLEAR = prove
 (`!e i t v.
     (!u. ht_occurs t u ==>
        REV_ASSOCD (ht_vinst i u) (CONS (v,ht_vinst i v) e) u = u) ==>
     ht_no_merge t v i /\
     (!u. ht_occurs (ht_close v 0 t) u ==> REV_ASSOCD (ht_vinst i u) e u = u)`,
  REWRITE_TAC[ht_no_merge;HT_CLOSE_OCCURS;REV_ASSOCD] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `u:term`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let ht_inst_abs_spec =
 `!r x ty e i t retry.
    ht_inst_ok (CONS (Var x ty,ht_vinst i (Var x ty)) e) i t r /\
    (~ht_no_merge t (Var x ty) i ==>
       ht_inst_ok e i (HLam ty (ht_close (Var x ty) 0 t)) retry)
    ==> ht_inst_ok e i (HLam ty (ht_close (Var x ty) 0 t))
        (if IS_RESULT r then Result(Abs x (TYPE_SUBST i ty) (RESULT r)) else
         if ~(CLASH r = ht_vinst i (Var x ty)) then r else retry)`;;

let HT_INST_ABS = prove
 (ht_inst_abs_spec,
  MATCH_MP_TAC result_INDUCT THEN REWRITE_TAC[IS_RESULT;CLASH;RESULT] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ht_inst_ok;ht_occurs;HT_CLOSE_OCCURS;REV_ASSOCD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_inst_ok;ht_occurs;HT_CLOSE_OCCURS] THEN
    REWRITE_TAC[ht_no_merge] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_inst_ok;HT_LOCAL_BIND;ht_occurs;ht_linst;ht_local_INJ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_INST_CLEAR)) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (fun th -> MP_TAC (SPEC `0` (MATCH_MP HT_INST_CLOSE th))) THEN
    REWRITE_TAC[ht_vinst]]);;

let HT_INST_EMPTY = prove
 (`!r i p. ht_inst_ok [] i p r ==> ht_localize (RESULT r) [] = ht_linst i p`,
  MATCH_MP_TAC result_INDUCT THEN REWRITE_TAC[ht_inst_ok;REV_ASSOCD;RESULT] THEN MESON_TAC[]);;

let HT_FRESH_INST = prove
 (`!r i p x ty.
    ht_inst_ok [] i p r ==>
    !u. ht_occurs p u ==>
        ~(ht_vinst i u = Var (VARIANT (RESULT r) x (TYPE_SUBST i ty)) (TYPE_SUBST i ty))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_INST_EMPTY) THEN
  MP_TAC(SPECL [`RESULT r`;`x:string`;`TYPE_SUBST i ty`] VARIANT) THEN
  REWRITE_TAC[GSYM (REWRITE_RULE[MEM] (SPECL [`t:term`;`[]:term list`;
        `x:string`;`ty:type`] HT_LOCAL_FREE))] THEN
  ASM_REWRITE_TAC[HT_LINST_OCCURS] THEN MESON_TAC[]);;

let HT_REPLACE_ID = prove
 (`!p. ht_lreplace (ht_limage []) p = p \/
       ~(!u. ht_occurs p u ==> ?x ty. u = Var x ty)`,
  REWRITE_TAC[TAUT `p \/ ~q <=> q ==> p`] THEN
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_lreplace;ht_occurs;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_lreplace_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ;ht_limage;REV_ASSOCD] THEN
    MESON_TAC[ht_localize;ht_find_ref];
    MESON_TAC[]]);;

let ht_inst_rename_spec =
 `!t i x ty z.
    (!u. ht_occurs (ht_localize t []) u ==>
          ~(ht_vinst i u = Var z (TYPE_SUBST i ty))) ==>
    let b = VSUBST [Var z ty,Var x ty] t in
    ht_no_merge (ht_localize b []) (Var z ty) i /\
    ht_close (Var z ty) 0 (ht_localize b []) =
      ht_close (Var x ty) 0 (ht_localize t [])`;;

let HT_INST_RENAME = prove
 (ht_inst_rename_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fresh") THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HT_LOCAL_VSUBST] THEN
    MP_TAC(SPECL [`t:term`;`x:string`;`ty:type`;`z:string`;`[]:(term#term)list`;
      `[Var z ty,Var x ty]`] HT_REPLACE_UNDER) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REV_ASSOCD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Var x ty = Var u a)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      REMOVE_THEN "fresh" (MP_TAC o SPEC `Var u a`) THEN
      ASM_REWRITE_TAC[HT_LOCAL_FREE;MEM;ht_vinst;VFREE_IN] THEN MESON_TAC[term_INJ];
      DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[HT_REPLACE_ID;HT_CLOSE_OCCURS;HT_LOCAL_VAR_ONLY]];
    DISCH_THEN(LABEL_TAC "renamed") THEN REWRITE_TAC[ht_no_merge;ht_vinst] THEN
    X_GEN_TAC `u:term` THEN STRIP_TAC THEN
    ASM_CASES_TAC `u = Var z ty` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ht_occurs (ht_close (Var z ty) 0
       (ht_localize (VSUBST [Var z ty,Var x ty] t) [])) u` MP_TAC THENL
     [ASM_REWRITE_TAC[HT_CLOSE_OCCURS];REMOVE_THEN "renamed" SUBST1_TAC THEN
      REMOVE_THEN "fresh" (MP_TAC o SPEC `u:term`) THEN ASM_REWRITE_TAC[HT_CLOSE_OCCURS] THEN MESON_TAC[]]]);;

let HT_INST_STEP = prove
 (`!x ty t e i.
     ht_inst_ok (CONS (Var x ty,Var x (TYPE_SUBST i ty)) e) i (ht_localize t [])
       (INST_CORE (CONS (Var x ty,Var x (TYPE_SUBST i ty)) e) i t) /\
     (~ht_no_merge (ht_localize t []) (Var x ty) i ==>
       let z = VARIANT (RESULT(INST_CORE [] i t)) x (TYPE_SUBST i ty) in
       ht_inst_ok e i (ht_localize (Abs x ty t) [])
         (INST_CORE e i (Abs z ty (VSUBST [Var z ty,Var x ty] t)))) ==>
     ht_inst_ok e i (ht_localize (Abs x ty t) []) (INST_CORE e i (Abs x ty t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;HT_LOCAL_BIND] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[INST_CORE] THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_vinst] HT_INST_ABS) THEN ASM_REWRITE_TAC[]);;

let HT_INST_COMB = prove
 (`!r s e i a b.
     ht_inst_ok e i a r /\ ht_inst_ok e i b s ==>
     ht_inst_ok e i (HApp a b)
       (if IS_CLASH r then r else if IS_CLASH s then s
        else Result (Comb (RESULT r) (RESULT s)))`,
  MATCH_MP_TAC result_INDUCT THEN REWRITE_TAC[IS_CLASH;RESULT] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_inst_ok;ht_occurs] THEN MESON_TAC[];
    GEN_TAC THEN MATCH_MP_TAC result_INDUCT THEN
    REWRITE_TAC[ht_inst_ok;ht_occurs;ht_localize;ht_linst;IS_CLASH;RESULT;ht_local_INJ] THEN
    MESON_TAC[]]);;

let ht_inst_core_lemma =
 `!n t e i. sizeof t = n ==> ht_inst_ok e i (ht_localize t []) (INST_CORE e i t)`;;

let HT_INST_CORE = prove
 (ht_inst_core_lemma,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  SUBGOAL_THEN `!t e i. sizeof t < n ==> ht_inst_ok e i (ht_localize t []) (INST_CORE e i t)`
    (LABEL_TAC "smaller") THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (K ALL_TAC) THEN GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `t:term` (cases "term")) THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ONCE_REWRITE_TAC[INST_CORE] THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ht_inst_ok;ht_occurs;ht_localize;ht_find_ref;
      ht_linst;ht_inst_ref;ht_vinst;ht_local_ref_INJ;UNWIND_THM1;UNWIND_THM2] THEN ASM_MESON_TAC[ht_vinst];
    ONCE_REWRITE_TAC[INST_CORE] THEN REWRITE_TAC[ht_inst_ok;ht_occurs;ht_localize;ht_linst];
    ONCE_REWRITE_TAC[INST_CORE] THEN REWRITE_TAC[ht_inst_ok;ht_occurs;ht_localize;ht_linst];
    ONCE_REWRITE_TAC[INST_CORE] THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ht_localize] THEN
    MATCH_MP_TAC HT_INST_COMB THEN CONJ_TAC THEN USE_THEN "smaller" MATCH_MP_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[sizeof]) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC HT_INST_STEP THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    CONJ_TAC THENL [USE_THEN "smaller" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[sizeof]) THEN ASM_ARITH_TAC;ALL_TAC]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ht_inst_ok [] i (ht_localize a2 []) (INST_CORE [] i a2)` ASSUME_TAC THENL
   [USE_THEN "smaller" MATCH_MP_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[sizeof]) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  let z = `VARIANT (RESULT (INST_CORE [] i a2)) a0 (TYPE_SUBST i a1)` in
  MP_TAC(SPECL [`a2:term`;`i:(type#type)list`;`a0:string`;`a1:type`;z] HT_INST_RENAME) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC (SPECL [`INST_CORE [] i a2`;`i:(type#type)list`;`ht_localize a2 []`;
      `a0:string`;`a1:type`] HT_FRESH_INST) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `z:string = VARIANT (RESULT (INST_CORE [] i a2)) a0 (TYPE_SUBST i a1)` THEN
  SUBGOAL_THEN `ht_localize (Abs a0 a1 a2) [] =
   ht_localize (Abs z a1 (VSUBST [Var z a1,Var a0 a1] a2)) []` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[HT_LOCAL_BIND];ALL_TAC] THEN
  MATCH_MP_TAC HT_INST_STEP THEN ASM_REWRITE_TAC[] THEN USE_THEN "smaller" MATCH_MP_TAC THEN
  SUBGOAL_THEN `sizeof (VSUBST [Var z a1,Var a0 a1] a2) = sizeof a2` SUBST1_TAC THENL
   [MATCH_MP_TAC SIZEOF_VSUBST THEN REWRITE_TAC[MEM;PAIR_EQ] THEN MESON_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[sizeof]) THEN ASM_ARITH_TAC]);;

let HT_LOCAL_INST = prove
 (`!t i. ht_localize (INST i t) [] = ht_linst i (ht_localize t [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INST_DEF] THEN MATCH_MP_TAC HT_INST_EMPTY THEN
  MP_TAC(SPEC `sizeof t` HT_INST_CORE) THEN MESON_TAC[]);;
