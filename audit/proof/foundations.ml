(* The only foundational X statements. No new assumptions are added
   to HOL Light. These definitions are independent of any input file. *)
needs "../../proof/outer_basis.ml";;

let ht_reflect_axiom name th tm =
  if dest_thm th <> ([],tm) then failwith ("unexpected statement of "^name);
  new_definition(mk_eq(mk_var(name,`:term`),ht_core_term tm));;

let ht_eta_prop = ht_reflect_axiom "ht_eta_prop" ETA_AX
  `!t:A->B. (\x. t x) = t`;;
let ht_select_prop = ht_reflect_axiom "ht_select_prop" SELECT_AX
  `!P (x:A). P x ==> P((@) P)`;;
let ht_infinity_prop = ht_reflect_axiom "ht_infinity_prop" INFINITY_AX
  `?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`;;

let ht_infinity_history = new_definition
 (let entry name rhs =
   let th = find (fun t -> fst(dest_const(lhs(concl t))) = name) (definitions()) in
   if hyp th <> [] || rand(concl th) <> rhs then failwith ("unexpected definition of "^name);
   mk_pair(mk_string name,ht_core_term rhs) in
  let inj = entry "ONE_ONE" `\f:A->B. !x1 x2. (f x1 = f x2) ==> (x1 = x2)`
  and surj = entry "ONTO" `\f:A->B. !y. ?x. y = f x` in
  mk_eq(`ht_infinity_history:(string#term)list`,
        mk_cons surj (mk_cons inj `ht_core_history`)));;

let HT_X_CORE = prove
 (`ht_history ht_mono_basis /\
   ht_in_scope ht_mono_basis ht_eta_prop /\ ht_in_scope ht_mono_basis ht_select_prop /\
   ht_wt ht_eta_prop /\ typeof ht_eta_prop = Bool /\
   ht_wt ht_select_prop /\ typeof ht_select_prop = Bool`,
  REWRITE_TAC[ht_mono_basis;ht_eta_prop;ht_select_prop] THEN CONV_TAC ht_core_compute);;

let HT_X_INFINITY = prove
 (`ht_history ht_infinity_history /\ ht_in_scope ht_infinity_history ht_infinity_prop /\
   ht_wt ht_infinity_prop /\ typeof ht_infinity_prop = Bool`,
  REWRITE_TAC[ht_infinity_history;ht_infinity_prop] THEN CONV_TAC ht_core_compute);;

let ht_foundational = new_definition
 `ht_foundational env p <=>
    (ht_includes env ht_mono_basis /\ (p = ht_eta_prop \/ p = ht_select_prop)) \/
    (ht_includes env ht_infinity_history /\ p = ht_infinity_prop)`;;

let HT_X_IDENTITY = prove
 (`!env p. ht_history env /\ ht_foundational env p ==>
     ht_wt p /\ typeof p = Bool /\
     ((p = ht_eta_prop \/ p = ht_select_prop) /\
        ht_delta (ht_interpret env) p = ht_delta (ht_interpret ht_mono_basis) p \/
      p = ht_infinity_prop /\
        ht_delta (ht_interpret env) p = ht_delta (ht_interpret ht_infinity_history) p)`,
  REWRITE_TAC[ht_foundational] THEN REPEAT GEN_TAC THEN
  MP_TAC HT_X_CORE THEN MP_TAC HT_X_INFINITY THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SLICE_EQ]);;

(* Model's current carrier of individuals cannot interpret INFINITY_AX.
   This fact is about ind_model, distinct from HOL Light's own ind. *)
let HT_FINITE_INDIVIDUALS = prove
 (`FINITE (UNIV:ind_model->bool)`,
  let s = `@s:num->bool. ~(s = {}) /\ FINITE s` in
  SUBGOAL_THEN `FINITE (@s:num->bool. ~(s = {}) /\ FINITE s)` ASSUME_TAC THENL
   [MP_TAC(SELECT_RULE(prove (`?s:num->bool. ~(s = {}) /\ FINITE s`,
     EXISTS_TAC `{0}` THEN REWRITE_TAC[NOT_INSERT_EMPTY;FINITE_SING]))) THEN SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (mk_comb(`IMAGE (mk_ind:num->ind_model)`,s)) THEN
    ASM_SIMP_TAC[FINITE_IMAGE;SUBSET;IN_IMAGE;IN_UNIV] THEN MESON_TAC[ind_model_tybij]]);;

let HT_NO_FINITE_INFINITY = prove
 (`~(?f:ind_model->ind_model. ONE_ONE f /\ ~ONTO f)`,
  REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`UNIV:ind_model->bool`;`f:ind_model->ind_model`] SURJECTIVE_IFF_INJECTIVE) THEN
  REWRITE_TAC[HT_FINITE_INDIVIDUALS;SUBSET_UNIV;IN_UNIV;ONE_ONE;ONTO] THEN MESON_TAC[]);;
