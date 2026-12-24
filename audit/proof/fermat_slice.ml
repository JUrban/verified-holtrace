(* The target pins the meaning of symbols it mentions and of symbols used
   in its axiom policy. Every type introduction still requires a proof. *)
needs "../proof/fermat_goal.ml";;
needs "../proof/type_rules.ml";;

let ht_flt_policy = new_definition
 `ht_flt_policy p <=> MEM p ht_flt_axioms`;;

let ht_flt_context = new_definition
 `ht_flt_context ds <=>
    ht_theory ht_flt_policy ds /\ ht_retains ds ht_flt_plan`;;

let HT_FLT_SLICE = prove
 (`!ds. ht_flt_context ds ==>
    ht_signature ds /\ ht_in_language ds ht_flt_goal /\
    (!p. ht_flt_policy p ==> ht_in_language ds p /\ ht_closed_rhs p /\
          ht_wt p /\ typeof p = Bool) /\
    (!d e c a b. MEM d ht_flt_plan /\ MEM e ds /\
       MEM (c,a) (ht_schemes d) /\ MEM (c,b) (ht_schemes e) ==> d = e) /\
    (!d e c k n s j m. MEM d ht_flt_plan /\ MEM e ds /\
       MEM (c,k,n) (ht_tyops d) /\ MEM (s,j,m) (ht_tyops e) /\ (c = s \/ k = j)
       ==> d = e)`,
  GEN_TAC THEN REWRITE_TAC[ht_flt_context;ht_flt_policy] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_signature ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_THEORY_SIGNATURE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_FLT_GOAL;HT_RETAIN_LANGUAGE];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_FLT_AXIOMS) THEN
    ASM_MESON_TAC[HT_RETAIN_LANGUAGE];
    MATCH_MP_TAC HT_RETAIN_IDENTITY THEN ASM_REWRITE_TAC[]]);;

let HT_FLT_WITNESSES = prove
 (`!ds name k a r vs p. ht_flt_context ds /\ MEM (HSubset name k a r vs p) ds ==>
    ?after before w.
      ds = APPEND after (CONS (HSubset name k a r vs p) before) /\
      ht_theory ht_flt_policy before /\ ht_can_declare before (HSubset name k a r vs p) /\
      ht_in_language before w /\ ht_wt w /\ typeof w = domain (typeof p) /\
      ht_xproof ht_flt_policy before [] (Comb p w)`,
  REWRITE_TAC[ht_flt_context] THEN MESON_TAC[HT_SUBSET_BEFORE]);;
