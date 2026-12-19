(* Shared reduction rules for single-file and segmented byte checks. *)
needs "../proof/full_fermat.ml";;

let HT_PARAMETERS_EVAL = prove
 (`!tys n args. ht_read_parameters tys n args =
    if n = 0 then SOME([]:type list,args:num list) else
       ht_bind (ht_read_index (LENGTH tys) args) (\q.
       ht_bind (ht_read_parameters tys (n-1) (SND q)) (\r.
         SOME(CONS (EL (FST q) tys) (FST r),SND r)))`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ht_read_parameters;NOT_SUC;ARITH_RULE `SUC n - 1 = n`]);;

let HT_LEGAL_TYPES_EVAL =
  let clause t =
    REWRITE_CONV [ht_legal_types;distinctness "ht_rule";injectivity "ht_rule";
                  RIGHT_FORALL_IMP_THM;IMP_CONJ;FORALL_UNWIND_THM2;FORALL_UNWIND_THM1] t in
  map clause [`ht_legal_types ds (HRefl t)`;`ht_legal_types ds (HAssume t)`;
    `ht_legal_types ds (HBeta t)`;`ht_legal_types ds (HTrans i j)`;
    `ht_legal_types ds (HComb i j)`;`ht_legal_types ds (HAbs t i)`;
    `ht_legal_types ds (HEqmp i j)`;`ht_legal_types ds (HDeduct i j)`;
    `ht_legal_types ds (HInst i sub)`;`ht_legal_types ds (HType i tys)`];;

let ht_full_clauses =
  let neg name = CONJUNCTS (distinctness name) in
  let both name = neg name @ map (CONV_RULE (RAND_CONV SYM_CONV) o SPEC_ALL) (neg name) in
  (HT_LEGAL_TYPES_EVAL @ both "ht_request" @ both "ht_entry" @
   [injectivity "ht_entry";injectivity "ht_request";ht_full_check;ht_full_initial;
    ht_full_fold;ht_full_finish;ht_full_record;ht_kind;ht_full_type;HT_PARAMETERS_EVAL;
    ht_resolve_constructor;ht_full_node;ht_full_term;ht_full_define;ht_brackets;
    ht_descriptor;ht_subset_entry;ht_new_index;ht_full_subset;ht_full_companion;
    ht_full_axiom;ht_admissible;ht_arguments;ht_named_permitted;ht_full_replaceable;
    ht_full_install;ht_full_claim;ht_subset_test;ht_entry_facts;ht_defeq;ht_bijections;
    ht_set_step;ht_matches;ht_unique_hyps]);;

let ht_full_compute = ht_language_compute ht_full_clauses;;
