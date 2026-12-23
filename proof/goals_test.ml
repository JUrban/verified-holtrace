(* The combined checker reads the same appendix in both stages.
   Use the original lines to check type names, and copied equations
   as candidates for alternate spellings of the axiom basis. *)
needs "../../proof/goals_basis.ml";;
needs "../../proof/echo_probe.ml";;

let ht_echo_test = new_definition
 `ht_echo_test src qs ps words ls =
    let candidates = ht_goals_candidates src ps in
    let plan = REVERSE (MAP (ht_scale_choose candidates) (TL(TL(TL(TL words))))) in
    if ht_probe_guard ls src ht_echo_goal plan /\
       words = ht_scale_vectors ht_echo_goal plan /\
       ALL (\p. ht_in_language src p /\ EX (ht_discharge p) ps) qs
    then SOME(LENGTH qs) else NONE`;;

let ht_echo_gate = new_definition
 `ht_echo_gate gs files =
    ht_bind (ht_read_spec gs) (\r.
    if files = [] \/ HD files = [] \/ ~(HD(HD files) = 10) then NONE else
    ht_bind (ht_lines (TL(HD files))) (\ls.
    ht_bind (ht_echo_rows ls (FST r) [] [] F) (\ps.
      ht_echo_test (FST r) (SND r) ps (MAP (\bs. ht_scale_unpack bs 256) (TL files)) ls)))`;;

let ht_goals_rules =
  [SPEC_ALL ht_goals_candidates; SPEC_ALL ht_basis_suggestion;
     SPEC_ALL ht_probe_guard; SPEC_ALL ht_probe_head; SPEC_ALL HT_PROBE_EVAL]
  @ CONJUNCTS (SPEC_ALL ht_basis_entry) @ CONJUNCTS (SPEC_ALL ht_probe_entry)
  @ [CONJUNCT1 ht_probe;REWRITE_RULE[APPEND] (CONJUNCT2 ht_probe)];;
