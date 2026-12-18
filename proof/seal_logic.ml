(* Two stacks suffice to check the side conditions for a constant.
   The first holds pending visits and active binders. The second holds
   the type variables seen while traversing the declared result type.
   A binder marker remains on the pending stack exactly over its body. *)
needs "../../proof/opaque_read.ml";;

let ht_seal_job_INDUCT,ht_seal_job_RECURSION = define_type
 "ht_seal_job = HInspect term | HCover type | HGather type | HScope term";;

let ht_seal_job_INJ = injectivity "ht_seal_job";;
let ht_seal_job_DISTINCT = distinctness "ht_seal_job";;

let ht_seal_marks = new_definition
 `ht_seal_marks xs = MAP (\x. HCover (Tyvar x)) xs`;;

let ht_seal_more = new_recursive_definition ht_seal_job_RECURSION
 `(ht_seal_more (HInspect tm) m = m) /\
  (ht_seal_more (HCover ty) m = m) /\
  (ht_seal_more (HGather ty) m = APPEND (ht_seal_marks (ht_tyvars ty)) m) /\
  (ht_seal_more (HScope v) m = m)`;;

let ht_seal_bound = new_definition
 `ht_seal_bound tm todo <=>
    !x ty. VFREE_IN (Var (ht_user x) ty) tm ==>
           MEM (HScope (Var (ht_user x) ty)) todo`;;

let ht_seal_one = new_recursive_definition ht_seal_job_RECURSION
 `(ht_seal_one (HInspect tm) m todo <=>
    ht_seal_bound tm todo /\ ALL (\x. MEM (HCover (Tyvar x)) m) (ht_tmvars tm)) /\
  (ht_seal_one (HCover ty) m todo <=>
    ALL (\x. MEM (HCover (Tyvar x)) m) (ht_tyvars ty)) /\
  (ht_seal_one (HGather ty) m todo <=> T) /\
  (ht_seal_one (HScope v) m todo <=> T)`;;

let ht_seal_ok = new_recursive_definition list_RECURSION
 `(ht_seal_ok m [] <=> T) /\
  (ht_seal_ok m (CONS j js) <=> ht_seal_one j m js /\ ht_seal_ok (ht_seal_more j m) js)`;;

let HT_SEAL_ROOT = prove
 (`!tm. ht_seal_ok [] [HGather (typeof tm);HInspect tm] <=>
    ht_sealed tm [] /\ ALL (\x. MEM x (ht_tyvars (typeof tm))) (ht_tmvars tm)`,
  REWRITE_TAC[ht_seal_ok;ht_seal_one;ht_seal_more;ht_seal_bound;HT_SEALED;
              ht_seal_marks;APPEND_NIL;MEM_MAP;ht_seal_job_INJ;type_INJ;MEM;
              MESON[] `(?y. P y /\ x = y) <=> P x`]);;


let HT_SEAL_TYPES = prove
 (`(!m js a b. ht_seal_ok m (CONS (HGather (Fun a b)) js) <=>
                ht_seal_ok m (CONS (HGather b) (CONS (HGather a) js))) /\
   (!m js a b. ht_seal_ok m (CONS (HCover (Fun a b)) js) <=>
                ht_seal_ok m (CONS (HCover b) (CONS (HCover a) js))) /\
   (!m js x. ht_seal_ok m (CONS (HGather (Tyvar x)) js) <=>
              ht_seal_ok (CONS (HCover (Tyvar x)) m) js) /\
   (!m js x. ht_seal_ok m (CONS (HCover (Tyvar x)) js) <=>
              MEM (HCover (Tyvar x)) m /\ ht_seal_ok m js) /\
   (!m js. ht_seal_ok m (CONS (HGather Bool) js) <=> ht_seal_ok m js) /\
   (!m js. ht_seal_ok m (CONS (HGather Ind) js) <=> ht_seal_ok m js) /\
   (!m js. ht_seal_ok m (CONS (HCover Bool) js) <=> ht_seal_ok m js) /\
   (!m js. ht_seal_ok m (CONS (HCover Ind) js) <=> ht_seal_ok m js)`,
  REWRITE_TAC[ht_seal_ok;ht_seal_more;ht_seal_one;ht_tyvars;ht_seal_marks;
              MAP_APPEND;MAP;APPEND;APPEND_ASSOC;ALL_APPEND;ALL] THEN MESON_TAC[]);;

let HT_SEAL_TERMS = prove
 (`(!m js ty. ht_seal_ok m (CONS (HInspect (Equal ty)) js) <=>
               ht_seal_ok m (CONS (HCover ty) js)) /\
   (!m js ty. ht_seal_ok m (CONS (HInspect (Select ty)) js) <=>
               ht_seal_ok m (CONS (HCover ty) js)) /\
   (!m js s ty. ht_seal_ok m (CONS (HInspect (Var s ty)) js) <=>
       (ht_user_var (Var s ty) ==> MEM (HScope (Var s ty)) js) /\
       ht_seal_ok m (CONS (HCover ty) js)) /\
   (!m js f x. ht_seal_ok m (CONS (HInspect (Comb f x)) js) <=>
       ht_seal_ok m (CONS (HInspect x) (CONS (HInspect f) js))) /\
   (!m js s ty b. ht_seal_ok m (CONS (HInspect (Abs s ty b)) js) <=>
       ht_seal_ok m (CONS (HInspect (Var s ty)) (CONS (HInspect b) (CONS (HScope (Var s ty)) js)))) /\
   (!m js v. ht_seal_ok m (CONS (HScope v) js) <=> ht_seal_ok m js)`,
  REWRITE_TAC[ht_seal_ok;ht_seal_more;ht_seal_one;ht_tmvars;ht_seal_bound;
              ALL_APPEND;VFREE_IN;MEM;ht_seal_job_INJ;ht_seal_job_DISTINCT;
              HT_USER_VAR;term_INJ;term_DISTINCT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN MESON_TAC[]);;
