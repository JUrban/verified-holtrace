(* The eight fixed-arity instructions. Match claims without building
   a named output sequent or running Model's ordered list operations.
   Lookups and the syntactic B check still use the original named DAG. *)
needs "../proof/local.ml";;

let ht_image = new_definition
 `ht_image h = set_of_list (ht_local_list h)`;;

let ht_image_eq = new_definition
 `ht_image_eq ty l r = HApp (HApp (HEq ty) l) r`;;

let ht_emit_claim = new_definition
 `ht_emit_claim k q hs p <=>
    ALL (\t. ht_wt t /\ typeof t = Bool) (CONS q k) /\
    PAIRWISE (\x y. ~(x = y)) (ht_local_list k) /\
    p = ht_localize q [] /\ hs = ht_image k`;;

let HT_EMIT_CLAIM = prove
 (`!h p k q. ht_matches (h,p) (k,q) <=>
     ht_emit_claim k q (ht_image h) (ht_localize p [])`,
  REWRITE_TAC[HT_LOCAL_MATCHES;ht_emit_claim;ht_image]);;

let HT_IMAGE_EQ = prove
 (`!l r. ht_localize (l === r) [] =
     ht_image_eq (typeof l) (ht_localize l []) (ht_localize r [])`,
  REWRITE_TAC[equation;ht_localize;ht_image_eq]);;

let HT_IMAGE_UNION = REWRITE_RULE[GSYM ht_image] HT_LOCAL_UNION;;
let HT_IMAGE_DISCHARGE = REWRITE_RULE[GSYM ht_image] HT_LOCAL_DISCHARGE;;

let HT_IMAGE_BASE = prove
 (`ht_image [] = {} /\ !t. ht_image [t] = {ht_localize t []}`,
  REWRITE_TAC[ht_image;ht_local_list;MAP;set_of_list]);;

let ht_fixed_rule = new_recursive_definition ht_rule_RECURSION
 `(ht_fixed_rule (HRefl t) <=> T) /\
  (ht_fixed_rule (HAssume t) <=> T) /\
  (ht_fixed_rule (HBeta t) <=> T) /\
  (ht_fixed_rule (HTrans i j) <=> T) /\
  (ht_fixed_rule (HComb i j) <=> T) /\
  (ht_fixed_rule (HAbs t i) <=> T) /\
  (ht_fixed_rule (HEqmp i j) <=> T) /\
  (ht_fixed_rule (HDeduct i j) <=> T) /\
  (ht_fixed_rule (HInst i sub) <=> F) /\
  (ht_fixed_rule (HType i tys) <=> F)`;;

let ht_direct = new_recursive_definition ht_rule_RECURSION
 `(ht_direct (HRefl t) db k q <=>
     ht_wt t /\ ht_emit_claim k q {}
       (ht_image_eq (typeof t) (ht_localize t []) (ht_localize t []))) /\
  (ht_direct (HAssume t) db k q <=>
     ht_wt t /\ typeof t = Bool /\
     ht_emit_claim k q {ht_localize t []} (ht_localize t [])) /\
  (ht_direct (HBeta t) db k q <=>
     ?x ty b. t = Comb (Abs x ty b) (Var x ty) /\ ht_wt b /\
       ht_emit_claim k q {} (ht_image_eq (typeof t) (ht_localize t []) (ht_localize b []))) /\
  (ht_direct (HTrans i j) db k q <=>
     ?a b l u v r. ht_get db i a (l === u) /\ ht_get db j b (v === r) /\
       ht_localize u [] = ht_localize v [] /\
       ht_emit_claim k q (ht_image a UNION ht_image b)
         (ht_image_eq (typeof l) (ht_localize l []) (ht_localize r []))) /\
  (ht_direct (HComb i j) db k q <=>
     ?a b f g x y. ht_get db i a (f === g) /\ ht_get db j b (x === y) /\
       ht_wt (Comb f x) /\
       ht_emit_claim k q (ht_image a UNION ht_image b)
         (ht_image_eq (codomain (typeof f))
            (HApp (ht_localize f []) (ht_localize x []))
            (HApp (ht_localize g []) (ht_localize y [])))) /\
  (ht_direct (HAbs t i) db k q <=>
     ?a x ty l r. t = Var x ty /\ ht_get db i a (l === r) /\
       ALL (\u. ~ht_occurs u (Var x ty)) (ht_local_list a) /\
       ht_emit_claim k q (ht_image a)
         (ht_image_eq (Fun ty (typeof l))
           (HLam ty (ht_close (Var x ty) 0 (ht_localize l [])))
           (HLam ty (ht_close (Var x ty) 0 (ht_localize r []))))) /\
  (ht_direct (HEqmp i j) db k q <=>
     ?r a b l m. ht_get db i a (l === r) /\ ht_get db j b m /\
       ht_localize l [] = ht_localize m [] /\
       ht_emit_claim k q (ht_image a UNION ht_image b) (ht_localize r [])) /\
  (ht_direct (HDeduct i j) db k q <=>
     ?a b l r. ht_get db i a l /\ ht_get db j b r /\
       ht_emit_claim k q ((ht_image a DELETE ht_localize r []) UNION
                          (ht_image b DELETE ht_localize l []))
         (ht_image_eq (typeof l) (ht_localize l []) (ht_localize r []))) /\
  (ht_direct (HInst i sub) db k q <=> F) /\
  (ht_direct (HType i tys) db k q <=> F)`;;

let ht_direct_spec =
 `!r db k q. ht_direct r db k q <=>
             ht_fixed_rule r /\ ht_set_step r db (k,q)`;;

let HT_DIRECT = prove
 (ht_direct_spec,
  let move = MESON[]
   `(?h p. (?x. R x h p) /\ Q h p) <=> ?x h p. R x h p /\ Q h p` in
  MATCH_MP_TAC ht_rule_INDUCT THEN
  REWRITE_TAC[ht_fixed_rule;ht_direct;HT_SET_STEP;ht_step;HT_EMIT_CLAIM;move] THEN
  REWRITE_TAC[GSYM HT_HAS_TYPE;HT_WT;GSYM HT_LOCAL_ACONV;
              GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM2] THEN
  REWRITE_TAC[HT_IMAGE_EQ;HT_IMAGE_UNION;HT_IMAGE_BASE;HT_IMAGE_DISCHARGE;
    HT_LOCAL_BIND;el 3 (CONJUNCTS ht_localize);typeof] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM;RIGHT_AND_EXISTS_THM] THENL
   [MESON_TAC[HT_LOCAL_ABS];MESON_TAC[HT_IMAGE_UNION]]);;

let HT_DIRECT_EXTEND = prove
 (`!r db k q. ht_set_valid db /\ ht_direct r db k q
      ==> ht_set_valid (CONS (k,q) db)`,
  MESON_TAC[HT_SET_EXTEND;HT_DIRECT]);;
