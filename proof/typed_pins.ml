(* The second law exposes the predicate, both conversion functions,
   the type operator index and the parameter list. A defining equation
   instead has a variable at the left of the outer equation. *)
needs "../../proof/typed_goals.ml";;
needs "../../proof/opindex.ml";;
needs "../../proof/full_fermat.ml";;

let ht_anchor_fact = new_recursive_definition ht_entry_RECURSION
 `(ht_anchor_fact (HDefine n t) = (Var (ht_user n) (typeof t) === t)) /\
  (ht_anchor_fact (HSubset n k a r vs p) = SND(ht_bijections k a r vs p))`;;

let ht_anchor_named = new_recursive_definition ht_entry_RECURSION
 `(ht_anchor_named (HDefine n t) <=> T) /\
  (ht_anchor_named (HSubset n k a r vs p) <=>
     k = 1 /\ n = "prod" \/ k = 2 /\ n = "num")`;;

let ht_anchor_words = new_definition
 `ht_anchor_words d = ht_expected_term (ht_anchor_fact d)`;;

let ht_anchor_plan = new_definition
 `ht_anchor_plan = MAP ht_anchor_words (REVERSE ht_flt_plan)`;;

let HT_ANCHOR_NAMED = EQT_ELIM
  (REWRITE_CONV [ht_flt_plan;ALL;ht_anchor_named;ARITH_EQ] `ALL ht_anchor_named ht_flt_plan`);;

let HT_ANCHOR_PLAN =
  let th = REWRITE_CONV [ht_anchor_plan;ht_flt_plan;REVERSE;APPEND;MAP] `ht_anchor_plan` in
  let compute = ht_language_compute
   [ht_expected_term;ht_expected_type;ht_expected_name;ht_bijections;
    ht_defeq;ht_anchor_words;ht_anchor_fact] in
  TRANS th (compute (rand(concl th)));;

let ht_anchor_text =
  let vector tm = String.concat " " (map (string_of_int o dest_small_numeral) (dest_list tm)) in
  String.concat "\n" (map vector (dest_list(rand(concl HT_ANCHOR_PLAN)))) ^ "\n";;

let () =
  if ht_fixture "../intro-anchors.tokens" <> ht_anchor_text then
    failwith "incorrect FLT declaration requirements";;

let HT_ANCHOR_VARS = prove
 (`!vs ws. MAP Tyvar vs = MAP Tyvar ws <=> vs = ws`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP;CONS_11;NOT_CONS_NIL;type_INJ]);;

let HT_ANCHOR_SUBSET = prove
 (`!ds n k a r vs p. ht_indexed ds /\ MEM (HSubset n k a r vs p) ds ==>
    (k = 1 ==> n = "prod") /\ (k = 2 ==> n = "num")`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_indexed] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`n:string`;`k:num`;`LENGTH(vs:string list)`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[HT_OPERATORS_MEMBER] THEN DISJ2_TAC THEN
    EXISTS_TAC `HSubset n k a r vs p` THEN ASM_REWRITE_TAC[ht_tyops;MEM];SIMP_TAC[]]);;

let HT_ANCHOR_IDENTIFIES = prove
 (`!ds d e. ht_indexed ds /\ MEM d ds /\ ht_anchor_named e /\
           ht_anchor_words d = ht_anchor_words e ==> d = e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  STRUCT_CASES_TAC (SPEC `e:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_anchor_named;ht_anchor_words;HT_EXPECT_INJ;ht_anchor_fact;ht_user;ht_defeq;
    ht_bijections;LET_DEF;LET_END_DEF;SND;equation;term_DISTINCT;term_INJ;
    ht_const;CONS_11;type_INJ;HT_TYAPP_INJ;HT_ANCHOR_VARS;injectivity "ht_entry"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ANCHOR_SUBSET]);;

(* No assumptions on the order or number of auxiliary definitions.
   Every required declaration has been seen or still has a vector
   waiting to be matched. Only a checked introduction can advance it. *)
let ht_anchors = new_definition
 `ht_anchors ds ws <=>
    !d. MEM d ht_flt_plan ==> MEM d ds \/ MEM (ht_anchor_words d) ws`;;

let HT_ANCHOR_REVERSE = prove
 (`!ds (d:ht_entry). MEM d (REVERSE ds) <=> MEM d ds`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;MEM;MEM_APPEND] THEN MESON_TAC[]);;

let HT_ANCHORS_START = prove
 (`ht_anchors [] ht_anchor_plan`,
  REWRITE_TAC[ht_anchors;ht_anchor_plan;MEM;MEM_MAP;HT_ANCHOR_REVERSE] THEN MESON_TAC[]);;

let HT_ANCHORS_MORE = prove
 (`!ds ws d. ht_anchors ds ws ==> ht_anchors (CONS d ds) ws`,
  REWRITE_TAC[ht_anchors;MEM] THEN MESON_TAC[]);;

let HT_ANCHORS_STEP = prove
 (`!ds w ws tm.
    ht_indexed ds /\ ht_anchors ds (CONS w ws) /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) /\ w = ht_expected_term tm ==>
    ht_anchors ds ws`,
  REWRITE_TAC[ht_anchors;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `e:ht_entry` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `e:ht_entry`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
  SUBGOAL_THEN `d:ht_entry = e` (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC HT_ANCHOR_IDENTIFIES THEN EXISTS_TAC `ds:ht_entry list` THEN
  ASM_REWRITE_TAC[ht_anchor_words] THEN
  MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_ANCHOR_NAMED) THEN
  ASM_MESON_TAC[ht_anchor_words]);;

let HT_ANCHORS_DONE = prove
 (`!bs ds. ht_full_check ht_flt_policy bs = SOME(ds,[],ht_flt_goal) /\ ht_anchors ds []
    ==> ht_flt_check bs = SOME ds`,
  REWRITE_TAC[ht_anchors;MEM;ht_flt_check;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind;FST;SND]);;
