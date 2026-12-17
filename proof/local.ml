(* Locally nameless comparison. An index counts intervening binders.
   The original typed variable survives when it is free. *)
needs "../proof/claim_set.ml";;

let ht_local_ref_INDUCT,ht_local_ref_RECURSION = define_type
 "ht_local_ref = HBound num | HFree term";;

let ht_local_INDUCT,ht_local_RECURSION = define_type
 "ht_local = HLeaf ht_local_ref | HEq type | HSel type
           | HApp ht_local ht_local | HLam type ht_local";;

let ht_local_ref_INJ = injectivity "ht_local_ref";;
let ht_local_ref_DISTINCT = distinctness "ht_local_ref";;
let ht_local_INJ = injectivity "ht_local";;
let ht_local_DISTINCT = distinctness "ht_local";;

let ht_next_ref = new_recursive_definition ht_local_ref_RECURSION
 `(ht_next_ref (HBound i) = HBound (SUC i)) /\
  (ht_next_ref (HFree t) = HFree t)`;;

let HT_NEXT_REF = prove
 (`(!r. ~(ht_next_ref r = HBound 0) /\ ~(HBound 0 = ht_next_ref r)) /\
   (!r s. ht_next_ref r = ht_next_ref s <=> r = s)`,
  CONJ_TAC THEN MATCH_MP_TAC ht_local_ref_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (REWRITE_TAC[ht_next_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT;NOT_SUC] THEN NO_TAC) THEN
  STRUCT_CASES_TAC (ISPEC `s:ht_local_ref` (cases "ht_local_ref")) THEN
  REWRITE_TAC[ht_next_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT;NOT_SUC;SUC_INJ]);;

let ht_find_ref = new_recursive_definition list_RECURSION
 `(ht_find_ref [] v = HFree v) /\
  (ht_find_ref (CONS h env) v =
     if h = v then HBound 0 else ht_next_ref (ht_find_ref env v))`;;

let HT_LOCAL_VARS = prove
 (`!env x y. ht_find_ref (MAP FST env) x = ht_find_ref (MAP SND env) y <=>
             ALPHAVARS env (x,y)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ht_find_ref;MAP;ALPHAVARS;ht_local_ref_INJ] THEN
  STRUCT_CASES_TAC (ISPEC `h:term#term` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[HT_NEXT_REF] THEN ASM_MESON_TAC[]);;

let ht_localize = new_recursive_definition term_RECURSION
 `(ht_localize (Var s ty) env = HLeaf (ht_find_ref env (Var s ty))) /\
  (ht_localize (Equal ty) env = HEq ty) /\
  (ht_localize (Select ty) env = HSel ty) /\
  (ht_localize (Comb f x) env = HApp (ht_localize f env) (ht_localize x env)) /\
  (ht_localize (Abs s ty t) env =
     HLam ty (ht_localize t (CONS (Var s ty) env)))`;;

let HT_LOCAL_RACONV = prove
 (`!t u env. ht_localize t (MAP FST env) = ht_localize u (MAP SND env) <=>
              RACONV env (t,u)`,
  MATCH_MP_TAC term_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `u:term` (cases "term")) THEN
  ASM_REWRITE_TAC[ht_localize;ht_local_INJ;ht_local_DISTINCT;HT_LOCAL_VARS;RACONV] THEN
  FIRST_X_ASSUM (fun th -> REWRITE_TAC[REWRITE_RULE[MAP] (SPECL
    [`a2':term`;`CONS (Var a0 a1,Var a0' a1') env`] th)]));;

let HT_LOCAL_ACONV = prove
 (`!t u. ht_localize t [] = ht_localize u [] <=> ACONV t u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ACONV;GSYM HT_LOCAL_RACONV;MAP]);;

let ht_local_list = new_definition
 `ht_local_list h = MAP (\t. ht_localize t []) h`;;

let HT_LOCAL_UNIQUE = prove
 (`!h. PAIRWISE (\x y. ~(x = y)) (ht_local_list h) <=> ht_unique_hyps h`,
  REWRITE_TAC[ht_local_list;PAIRWISE_MAP;HT_LOCAL_ACONV] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_unique_hyps;PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM;GSYM EX_MEM] THEN MESON_TAC[]);;

let HT_LOCAL_SET = prove
 (`!h k. set_of_list (ht_local_list h) = set_of_list (ht_local_list k) <=>
     ALL (\t. EX (ACONV t) k) h /\ ALL (\u. EX (\t. ACONV t u) h) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION;IN_SET_OF_LIST;ht_local_list;MEM_MAP;
    GSYM ALL_MEM;GSYM EX_MEM;GSYM HT_LOCAL_ACONV] THEN
  MESON_TAC[]);;

let HT_LOCAL_MATCHES = prove
 (`!h p k q. ht_matches (h,p) (k,q) <=>
    ALL (\t. ht_wt t /\ typeof t = Bool) (CONS q k) /\
    PAIRWISE (\x y. ~(x = y)) (ht_local_list k) /\
    ht_localize p [] = ht_localize q [] /\
    set_of_list (ht_local_list h) = set_of_list (ht_local_list k)`,
  REWRITE_TAC[ht_matches;HT_LOCAL_UNIQUE;HT_LOCAL_SET;HT_LOCAL_ACONV]);;

let HT_REF_FREE = prove
 (`!env t v. ht_find_ref env t = HFree v <=> t = v /\ ~MEM v env`,
  let lift = prove
   (`!r v. ht_next_ref r = HFree v <=> r = HFree v`,
    MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_next_ref;ht_local_ref_DISTINCT]) in
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_find_ref;MEM;ht_local_ref_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_local_ref_DISTINCT;lift] THEN ASM_MESON_TAC[]);;

let ht_occurs = new_recursive_definition ht_local_RECURSION
 `(ht_occurs (HLeaf r) v <=> r = HFree v) /\
  (ht_occurs (HEq ty) v <=> F) /\
  (ht_occurs (HSel ty) v <=> F) /\
  (ht_occurs (HApp f x) v <=> ht_occurs f v \/ ht_occurs x v) /\
  (ht_occurs (HLam ty body) v <=> ht_occurs body v)`;;

let HT_LOCAL_FREE = prove
 (`!t env x ty. ht_occurs (ht_localize t env) (Var x ty) <=>
     ~MEM (Var x ty) env /\ VFREE_IN (Var x ty) t`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_occurs;HT_REF_FREE;VFREE_IN;term_DISTINCT;MEM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

let HT_LOCAL_ABS = prove
 (`!h x ty. ~EX (VFREE_IN (Var x ty)) h <=>
     ALL (\t. ~ht_occurs t (Var x ty)) (ht_local_list h)`,
  REWRITE_TAC[ht_local_list;ALL_MAP;o_DEF;HT_LOCAL_FREE;MEM] THEN REWRITE_TAC[
              GSYM ALL_MEM;GSYM EX_MEM] THEN MESON_TAC[]);;

let HT_LOCAL_UNION = prove
 (`!h k. set_of_list (ht_local_list (TERM_UNION h k)) =
     set_of_list (ht_local_list h) UNION set_of_list (ht_local_list k)`,
  REWRITE_TAC[ht_local_list;EXTENSION;IN_UNION;IN_SET_OF_LIST;MEM_MAP] THEN
  MESON_TAC[TERM_UNION_NONEW;TERM_UNION_THM;HT_LOCAL_ACONV]);;

let HT_LOCAL_DISCHARGE = prove
 (`!p h. set_of_list (ht_local_list (FILTER ((~) o ACONV p) h)) =
          set_of_list (ht_local_list h) DELETE (ht_localize p [])`,
  REWRITE_TAC[ht_local_list;EXTENSION;IN_DELETE;IN_SET_OF_LIST;MEM_MAP;
              MEM_FILTER;o_THM;GSYM HT_LOCAL_ACONV] THEN MESON_TAC[]);;


(* Closing a new abstraction over an existing empty-environment
   projection permits bottom-up construction from shared child nodes. *)
let ht_close_ref = new_recursive_definition ht_local_ref_RECURSION
 `(ht_close_ref v k (HBound i) = HBound i) /\
  (ht_close_ref v k (HFree t) = if t = v then HBound k else HFree t)`;;

let ht_close = new_recursive_definition ht_local_RECURSION
 `(ht_close v k (HLeaf r) = HLeaf (ht_close_ref v k r)) /\
  (ht_close v k (HEq ty) = HEq ty) /\
  (ht_close v k (HSel ty) = HSel ty) /\
  (ht_close v k (HApp f x) = HApp (ht_close v k f) (ht_close v k x)) /\
  (ht_close v k (HLam ty body) = HLam ty (ht_close v (SUC k) body))`;;

let HT_NEXT_CLOSE = prove
 (`!r v k. ht_next_ref (ht_close_ref v k r) =
            ht_close_ref v (SUC k) (ht_next_ref r)`,
  MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_next_ref;ht_close_ref] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ht_next_ref]);;

let HT_CLOSE_REF = prove
 (`!env v t. ht_find_ref (APPEND env [v]) t =
     ht_close_ref v (LENGTH env) (ht_find_ref env t)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[APPEND;LENGTH;ht_find_ref;ht_close_ref;ht_next_ref] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_close_ref;HT_NEXT_CLOSE] THEN
  ASM_MESON_TAC[]);;

let HT_LOCAL_CLOSE = prove
 (`!t env v. ht_localize t (APPEND env [v]) =
     ht_close v (LENGTH env) (ht_localize t env)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_close;HT_CLOSE_REF] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  FIRST_X_ASSUM (fun th -> REWRITE_TAC[REWRITE_RULE[APPEND;LENGTH]
    (SPECL [`CONS (Var a0 a1) env`;`v:term`] th)]));;

let HT_LOCAL_BIND = prove
 (`!x ty t. ht_localize (Abs x ty t) [] =
     HLam ty (ht_close (Var x ty) 0 (ht_localize t []))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_localize] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND;LENGTH] (SPECL [`t:term`;`[]:term list`;
    `Var x ty`] HT_LOCAL_CLOSE)]);;


let HT_CLOSE_UNUSED = prove
 (`!t v k. ~ht_occurs t v ==> ht_close v k t = t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs;ht_close;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_close_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    MESON_TAC[];MESON_TAC[]]);;

