(* The projected tests cover all ten rules. Keep the claimed sequent
   in its named form after the comparison. *)
needs "../proof/direct.ml";;
needs "../proof/local_inst.ml";;

let ht_projected = new_recursive_definition ht_rule_RECURSION
 `(ht_projected (HRefl t) = ht_direct (HRefl t)) /\
  (ht_projected (HAssume t) = ht_direct (HAssume t)) /\
  (ht_projected (HBeta t) = ht_direct (HBeta t)) /\
  (ht_projected (HTrans i j) = ht_direct (HTrans i j)) /\
  (ht_projected (HComb i j) = ht_direct (HComb i j)) /\
  (ht_projected (HAbs t i) = ht_direct (HAbs t i)) /\
  (ht_projected (HEqmp i j) = ht_direct (HEqmp i j)) /\
  (ht_projected (HDeduct i j) = ht_direct (HDeduct i j)) /\
  (ht_projected (HInst i sub) = \db k q.
     ?a l. ht_get db i a l /\ ALL (\p. ht_replacement (SND p) (FST p)) sub /\
       ht_emit_claim k q (set_of_list (MAP (ht_lreplace (ht_limage sub)) (ht_local_list a)))
          (ht_lreplace (ht_limage sub) (ht_localize l []))) /\
  (ht_projected (HType i tys) = \db k q.
     ?a l. ht_get db i a l /\ ALL (\p. ht_typevar (SND p)) tys /\
       ht_emit_claim k q (set_of_list (MAP (ht_linst tys) (ht_local_list a)))
          (ht_linst tys (ht_localize l [])))`;;

let HT_LOCAL_MAP = prove
 (`(!a sub. ht_local_list (MAP (VSUBST sub) a) =
      MAP (ht_lreplace (ht_limage sub)) (ht_local_list a)) /\
   (!a tys. ht_local_list (MAP (INST tys) a) =
      MAP (ht_linst tys) (ht_local_list a))`,
  REWRITE_TAC[ht_local_list] THEN CONJ_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;HT_LOCAL_VSUBST;HT_LOCAL_INST]);;

let ht_projected_spec =
 `!r db k q. ht_projected r db k q <=> ht_set_step r db (k,q)`;;

let HT_PROJECTED = prove
 (ht_projected_spec,
  let move = MESON[]
   `(?h p. (?x. R x h p) /\ Q h p) <=> ?x h p. R x h p /\ Q h p` in
  MATCH_MP_TAC ht_rule_INDUCT THEN REWRITE_TAC[ht_projected;HT_DIRECT;ht_fixed_rule] THEN
  REWRITE_TAC[HT_SET_STEP;ht_step;move;HT_EMIT_CLAIM;HT_SUBST_CHECK;HT_TYSUBST_CHECK;
     GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM2] THEN
  REWRITE_TAC[ht_image;HT_LOCAL_MAP;HT_LOCAL_VSUBST;HT_LOCAL_INST]);;

let HT_PROJECTED_EXTEND = prove
 (`!r db k q. ht_set_valid db /\ ht_projected r db k q
      ==> ht_set_valid (CONS (k,q) db)`,
  MESON_TAC[HT_SET_EXTEND;HT_PROJECTED]);;

(* Both examples require the abstract fresh-name case of Model. *)
let HT_PROJECTED_CAPTURE = prove
 (`ht_localize
    (VSUBST [Var "x" Bool,Var "y" Bool] (Abs "x" Bool (Var "y" Bool))) [] =
      HLam Bool (HLeaf (HFree (Var "x" Bool))) /\
   ht_localize
    (INST [Bool,Tyvar "A"] (Abs "x" (Tyvar "A") (Var "x" Bool))) [] =
      HLam Bool (HLeaf (HFree (Var "x" Bool)))`,
  REWRITE_TAC[HT_LOCAL_VSUBST;HT_LOCAL_INST;ht_localize;ht_find_ref;ht_next_ref;
    ht_lreplace;ht_lreplace_ref;ht_limage;ht_linst;ht_inst_ref;ht_vinst;
    REV_ASSOCD;TYPE_SUBST;term_INJ;type_DISTINCT] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN
  REWRITE_TAC[ht_find_ref;ht_next_ref;ht_lreplace_ref;ht_limage;ht_localize;REV_ASSOCD;
    ht_inst_ref;ht_vinst;TYPE_SUBST]);;
