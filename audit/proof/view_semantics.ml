(* The semantics of an alpha class takes a type valuation, an
   interpretation of typed names, and a stack for bound indices. *)
needs "../proof/universe.ml";;

let ht_veval = new_recursive_definition ht_view_tm_RECURSION
 `(ht_veval (u:ht_cosmos) d v env (HVFree x a) = v (x,a)) /\
  (ht_veval u d v env (HVBound i) = EL i env) /\
  (ht_veval u d v env (HVEq a) = ht_uequal u (d a)) /\
  (ht_veval u d v env (HVSel a) = ht_uselect u (d a)) /\
  (ht_veval u d v env (HVApp f t) = ht_uapp u (ht_veval u d v env f) (ht_veval u d v env t)) /\
  (ht_veval u d v env (HVAbs a b) = ht_ulam u (d a) (\x. ht_veval u d v (CONS x env) b))`;;

let ht_vscope = new_recursive_definition ht_view_tm_RECURSION
 `(ht_vscope k (HVFree x a) <=> T) /\
  (ht_vscope k (HVBound i) <=> i < k) /\
  (ht_vscope k (HVEq a) <=> T) /\
  (ht_vscope k (HVSel a) <=> T) /\
  (ht_vscope k (HVApp f t) <=> ht_vscope k f /\ ht_vscope k t) /\
  (ht_vscope k (HVAbs a b) <=> ht_vscope (SUC k) b)`;;

let HT_VSCOPE_CLOSE = prove
 (`!t x a k. ht_vscope k t ==> ht_vscope (SUC k) (ht_view_close x a k t)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_vscope;ht_view_close] THEN
  REPEAT STRIP_TAC THEN TRY (COND_CASES_TAC THEN REWRITE_TAC[ht_vscope;LT]) THEN
  ASM_MESON_TAC[LT]);;

let HT_VSCOPE_PLAIN = prove
 (`!t. ht_vscope 0 (ht_plain_view t)`,
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN REWRITE_TAC[ht_vscope;ht_plain_view] THEN
  MESON_TAC[HT_VSCOPE_CLOSE]);;

let HT_VEVAL_STACK = prove
 (`!t (u:ht_cosmos) d v env rest. ht_vscope (LENGTH env) t ==>
    ht_veval u d v (APPEND env rest) t = ht_veval u d v env t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_vscope;ht_veval] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[EL_APPEND];
    ASM_MESON_TAC[];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`u:ht_cosmos`;`d:ht_plain_type->A->bool`;
      `v:string#ht_plain_type->A`;`CONS (x:A) env`;`rest:A list`]) THEN
    ASM_REWRITE_TAC[LENGTH;APPEND]]);;

let HT_VEVAL_BASE = prove
 (`!t (u:ht_cosmos) d v env. ht_vscope 0 t ==>
    ht_veval u d v env t = ht_veval u d v [] t`,
  MESON_TAC[HT_VEVAL_STACK;LENGTH;APPEND]);;

let HT_VEVAL_CLOSE = prove
 (`!t (u:ht_cosmos) d v env n a z. ht_vscope (LENGTH env) t ==>
    ht_veval u d v (APPEND env [z]) (ht_view_close n a (LENGTH env) t) =
    ht_veval u d (((n,a) |-> z) v) env t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_vscope;ht_view_close;ht_veval] THEN
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_veval;EL_APPEND;LT_REFL;SUB_REFL;EL;HD;VALMOD;PAIR_EQ];
    ASM_REWRITE_TAC[EL_APPEND];
    ASM_MESON_TAC[];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`u:ht_cosmos`;`d:ht_plain_type->A->bool`;
      `v:string#ht_plain_type->A`;`CONS (x:A) env`;`n:string`;`a:ht_plain_type`;`z:A`]) THEN
    ASM_REWRITE_TAC[LENGTH;APPEND]]);;

let HT_VEVAL_ABS = prove
 (`!t (u:ht_cosmos) d v n a. ht_vscope 0 t ==>
    ht_veval u d v [] (ht_plain_abs n a t) =
    ht_ulam u (d a) (\z. ht_veval u d (((n,a) |-> z) v) [] t)`,
  REWRITE_TAC[ht_plain_abs;ht_veval] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:A` THEN
  MP_TAC (SPECL [`t:ht_view_tm`;`u:ht_cosmos`;`d:ht_plain_type->A->bool`;
     `v:string#ht_plain_type->A`;`[]:A list`;`n:string`;`a:ht_plain_type`;`z:A`] HT_VEVAL_CLOSE) THEN
  ASM_REWRITE_TAC[LENGTH;APPEND]);;

let HT_VEVAL_AGREE = prove
 (`!t (u:ht_cosmos) d v w env.
     (!x a. ht_view_free x a t ==> v (x,a) = w (x,a))
     ==> ht_veval u d v env t = ht_veval u d w env t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_free;ht_veval] THEN
  REPEAT STRIP_TAC THEN TRY (AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC) THEN
  ASM_MESON_TAC[]);;

let HT_VEVAL_INDEPENDENT = prove
 (`!t (u:ht_cosmos) d v n a z.
     ~ht_view_free n a t ==>
     ht_veval u d (((n,a) |-> z) v) [] t = ht_veval u d v [] t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_VEVAL_AGREE THEN
  REWRITE_TAC[VALMOD;PAIR_EQ] THEN ASM_MESON_TAC[]);;

let ht_vterms = new_definition
 `ht_vterms (u:ht_cosmos) d v sub p = ht_veval u d v []
    (ht_plain_view (REV_ASSOCD (HVarM (FST p) (SND p)) sub (HVarM (FST p) (SND p))))`;;

let HT_VEVAL_SUBST = prove
 (`!t (u:ht_cosmos) d v env sub.
    ht_veval u d v env (ht_view_subst sub t) =
    ht_veval u d (ht_vterms u d v sub) env t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_subst;ht_veval] THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ht_vterms;FST;SND] THEN MATCH_MP_TAC HT_VEVAL_BASE THEN
    REWRITE_TAC[HT_VSCOPE_PLAIN];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

let HT_VEVAL_INST = prove
 (`!t (u:ht_cosmos) d v env sub.
    ht_veval u d v env (ht_view_inst sub t) =
    ht_veval u (d o ht_plain_subst sub) (\p. v (FST p,ht_plain_subst sub (SND p))) env t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_inst;ht_veval;o_THM;FST;SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VSCOPE_SUBST = prove
 (`!t k sub. ht_vscope k t ==> ht_vscope k (ht_view_subst sub t)`,
  SUBGOAL_THEN `!t k. ht_vscope 0 t ==> ht_vscope k t` ASSUME_TAC THENL
   [SUBGOAL_THEN `!t i j. ht_vscope i t /\ i <= j ==> ht_vscope j t` MP_TAC THENL
     [MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_vscope] THEN
      MESON_TAC[LTE_TRANS;LE_SUC];
      MESON_TAC[LE_0]];
    MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_subst;ht_vscope] THEN
    ASM_MESON_TAC[HT_VSCOPE_PLAIN]]);;

let HT_VSCOPE_INST = prove
 (`!t k sub. ht_vscope k (ht_view_inst sub t) <=> ht_vscope k t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_inst;ht_vscope] THEN MESON_TAC[]);;
