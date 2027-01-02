(* The slow comparison uses two stacks of binders. The same relation
   covers alpha comparison, matching under a changed binder, and type
   instantiation when two variables of different type become identical.
   k counts binders internal to the compared term. *)
needs "../proof/fast_subst.ml";;

let ht_fast_ref = new_recursive_definition list_RECURSION
 `(ht_fast_ref [] k x a = HVFree x a) /\
  (ht_fast_ref (CONS v e) k x a =
     if (x,a) = v then HVBound k else ht_fast_ref e (SUC k) x a)`;;

let ht_fast_scope = new_recursive_definition ht_view_tm_RECURSION
 `(ht_fast_scope e k (HVFree x a) = ht_fast_ref e k x a) /\
  (ht_fast_scope e k (HVBound i) = HVBound i) /\
  (ht_fast_scope e k (HVEq a) = HVEq a) /\
  (ht_fast_scope e k (HVSel a) = HVSel a) /\
  (ht_fast_scope e k (HVApp f t) = HVApp (ht_fast_scope e k f) (ht_fast_scope e k t)) /\
  (ht_fast_scope e k (HVAbs a b) = HVAbs a (ht_fast_scope e (SUC k) b))`;;

let HT_FAST_SCOPE_EMPTY = prove
 (`!t k. ht_fast_scope [] k t = t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_fast_scope;ht_fast_ref] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FAST_SCOPE_PUSH = prove
 (`!t e k x a. ht_fast_scope e (SUC k) (ht_view_close x a k t) =
       ht_fast_scope (CONS (x,a) e) k t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_fast_scope;ht_view_close;ht_fast_ref;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ht_fast_scope]);;

let HT_FAST_REF_FREE = prove
 (`!e k x a. ~MEM (x,a) e ==> ht_fast_ref e k x a = HVFree x a`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ht_fast_ref;DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_FAST_SCOPE_FREE = prove
 (`!t e k. (!x a. ht_view_free x a t ==> ~MEM (x,a) e)
           ==> ht_fast_scope e k t = t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_free;ht_fast_scope] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[HT_FAST_REF_FREE]);;

let HT_FAST_SUBST_NIL = prove
 (`(!t. ht_view_subst [] t = t) /\ (!t. ht_view_inst [] t = t)`,
  let ty = prove
   (`(!a. ht_plain_subst [] a = a) /\ (!xs. ht_plain_substs [] xs = xs)`,
    MATCH_MP_TAC ht_plain_type_INDUCT THEN REWRITE_TAC[ht_plain_subst;REV_ASSOCD] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  CONJ_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_subst;ht_view_inst;REV_ASSOCD;ht_plain_view;ty] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_fast_compare = new_definition
 `ht_fast_compare tys sub e f p t <=>
    ht_view_subst sub (ht_view_inst tys (ht_fast_scope e 0 (ht_plain_view p))) =
    ht_fast_scope f 0 (ht_plain_view t)`;;

let HT_FAST_COMPARE_ROOT = prove
 (`(!sub p t. ht_fast_compare [] sub [] [] p t <=>
              ht_view_subst sub (ht_plain_view p) = ht_plain_view t) /\
   (!tys p t. ht_fast_compare tys [] [] [] p t <=>
              ht_view_inst tys (ht_plain_view p) = ht_plain_view t) /\
   (!p t. ht_fast_compare [] [] [] [] p t <=> ht_plain_view p = ht_plain_view t)`,
  REWRITE_TAC[ht_fast_compare;HT_FAST_SCOPE_EMPTY;HT_FAST_SUBST_NIL]);;

let HT_FAST_COMPARE_ABS = prove
 (`!tys sub e f x a y b p t.
     ht_plain_subst tys a = b /\
     ht_fast_compare tys sub (CONS (x,a) e) (CONS (y,b) f) p t
     ==> ht_fast_compare tys sub e f (HAbsM x a p) (HAbsM y b t)`,
  REWRITE_TAC[ht_fast_compare;ht_plain_view;ht_fast_scope;HT_FAST_SCOPE_PUSH;
              ht_view_subst;ht_view_inst] THEN MESON_TAC[]);;

let HT_FAST_COMPARE_APP = prove
 (`!tys sub e f p q t u.
     ht_fast_compare tys sub e f p t /\ ht_fast_compare tys sub e f q u
     ==> ht_fast_compare tys sub e f (HAppM p q) (HAppM t u)`,
  REWRITE_TAC[ht_fast_compare;ht_plain_view;ht_fast_scope;ht_view_inst;ht_view_subst] THEN
  MESON_TAC[]);;

(* The first matching binder on either side must be the same stack
   entry. In particular a nearer binder on just one side blocks reuse. *)
let ht_fast_bound = new_recursive_definition list_RECURSION
 `(ht_fast_bound [] (x:string#ht_plain_type) (y:string#ht_plain_type) <=> F) /\
  (ht_fast_bound (CONS h es) x y <=>
     if x = FST h \/ y = SND h then x = FST h /\ y = SND h
     else ht_fast_bound es x y)`;;

let HT_FAST_BOUND = prove
 (`!es k x a y b. ht_fast_bound es (x,a) (y,b) ==>
      ?i. ht_fast_ref (MAP FST es) k x a = HVBound i /\
          ht_fast_ref (MAP SND es) k y b = HVBound i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_fast_bound;MAP;ht_fast_ref] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_FAST_COMPARE_BOUND = prove
 (`!tys sub es x a y b. ht_fast_bound es (x,a) (y,b) ==>
     ht_fast_compare tys sub (MAP FST es) (MAP SND es) (HVarM x a) (HVarM y b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_fast_compare;ht_plain_view;ht_fast_scope] THEN
  MP_TAC (SPECL [`es:((string#ht_plain_type)#(string#ht_plain_type))list`;
     `0`;`x:string`;`a:ht_plain_type`;`y:string`;`b:ht_plain_type`] HT_FAST_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_view_inst;ht_view_subst]);;

let HT_FAST_COMPARE_FREE = prove
 (`!tys sub e f x a t.
     ~MEM (x,a) e /\ (!y b. MEM (y,b) f ==> ~ht_view_free y b (ht_plain_view t)) /\
     ht_view_subst sub (HVFree x (ht_plain_subst tys a)) = ht_plain_view t
     ==> ht_fast_compare tys sub e f (HVarM x a) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_fast_compare;ht_plain_view;ht_fast_scope;HT_FAST_REF_FREE;ht_view_inst] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HT_FAST_SCOPE_FREE THEN ASM_MESON_TAC[]);;

let HT_FAST_COMPARE_PRIMITIVES = prove
 (`!tys sub e f a b. ht_plain_subst tys a = b ==>
     ht_fast_compare tys sub e f (HEqM a) (HEqM b) /\
     ht_fast_compare tys sub e f (HSelM a) (HSelM b)`,
  SIMP_TAC[ht_fast_compare;ht_plain_view;ht_fast_scope;ht_view_inst;ht_view_subst]);;

(* Pointer equality below binders can be used if the free-variable
   filter excludes the active mask and both sides of every changed
   binder pair. The two environments can still contain common binders. *)
let HT_FAST_REF_SHARED = prove
 (`!es k x a sub.
     ht_view_subst sub (HVFree x a) = HVFree x a /\
     (!v. MEM v es /\ ~(FST v = SND v) ==> ~((x,a) = FST v) /\ ~((x,a) = SND v))
     ==> ht_view_subst sub (ht_fast_ref (MAP FST es) k x a) =
         ht_fast_ref (MAP SND es) k x a`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[MAP;ht_fast_ref];ALL_TAC] THEN
  FIRST_X_ASSUM (LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diff")) THEN
  REWRITE_TAC[MAP;ht_fast_ref] THEN
  SUBGOAL_THEN `(x,a) = FST h <=> (x:string,a:ht_plain_type) = SND h` SUBST1_TAC THENL
   [USE_THEN "diff" (MP_TAC o SPEC `h:(string#ht_plain_type)#(string#ht_plain_type)`) THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ht_view_subst] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "diff" MP_TAC THEN REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let HT_FAST_SCOPE_SHARED = prove
 (`!t es k sub.
     (!x a. ht_view_free x a t ==>
       ht_view_subst sub (HVFree x a) = HVFree x a /\
       (!v. MEM v es /\ ~(FST v = SND v) ==> ~((x,a) = FST v) /\ ~((x,a) = SND v)))
     ==> ht_view_subst sub (ht_fast_scope (MAP FST es) k t) =
         ht_fast_scope (MAP SND es) k t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_fast_scope;ht_view_free;ht_view_subst] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
      MATCH_MP_TAC HT_FAST_REF_SHARED THEN MP_TAC th) THEN REWRITE_TAC[ht_view_subst] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let HT_FAST_COMPARE_SHARED = prove
 (`!p es sub.
     (!x a. ht_view_free x a (ht_plain_view p) ==>
         ht_view_subst sub (HVFree x a) = HVFree x a /\
         (!v. MEM v es /\ ~(FST v = SND v) ==> ~((x,a) = FST v) /\ ~((x,a) = SND v)))
     ==> ht_fast_compare [] sub (MAP FST es) (MAP SND es) p p`,
  REWRITE_TAC[ht_fast_compare;HT_FAST_SUBST_NIL] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC HT_FAST_SCOPE_SHARED THEN ASM_REWRITE_TAC[]);;
