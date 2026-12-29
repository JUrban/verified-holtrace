(* A small, checked front end to the streaming engine. Its only inputs
   are the raw goals and byte views of the comparison vectors. The
   vector order is a hint. Reconstruct the plan in that order, check it
   covers the entire specification and the basis, then compare every
   word. No conclusion relies on the search returning the right entry. *)
needs "../../proof/request_theorems.ml";;
needs "../../proof/typed_requirements.ml";;

let ht_scale_unpack = new_recursive_definition list_RECURSION
 `(ht_scale_unpack [] lo = []) /\
  (ht_scale_unpack (CONS b bs) lo =
     if lo = 256 then ht_scale_unpack bs b
     else CONS (lo + 256 * b) (ht_scale_unpack bs 256))`;;

let ht_scale_choose = new_recursive_definition list_RECURSION
 `(ht_scale_choose [] w = HDefine "" (Equal Bool)) /\
  (ht_scale_choose (CONS d ds) w =
     if ht_anchor_words d = w then d else ht_scale_choose ds w)`;;

let ht_scale_guard = new_definition
 `ht_scale_guard src qs g plan <=>
    ht_wt g /\ typeof g = Bool /\ ht_closed_rhs g /\
    ALL (\p. ht_in_language src p /\ ht_discharge p g) qs /\
    ALL ht_anchor_named plan /\ ALL (\d. MEM d plan) src /\
    ALL (\n. MEM n (MAP FST (ht_symbols plan))) ht_axiom_names /\
    ht_standard_meanings plan /\ LENGTH plan < 2 EXP 64`;;

let ht_scale_vectors = new_definition
 `ht_scale_vectors g plan =
    CONS (ht_expected_term g)
      (APPEND (MAP ht_expected_term ht_flt_axioms)
              (MAP ht_anchor_words (REVERSE plan)))`;;

let ht_scale_test = new_definition
 `ht_scale_test src qs words =
    let g = HD qs in
    let candidates = APPEND src ht_axiom_basis in
    let plan = REVERSE (MAP (ht_scale_choose candidates) (TL(TL(TL(TL words))))) in
    if ht_scale_guard src qs g plan /\ words = ht_scale_vectors g plan
    then SOME(LENGTH qs) else NONE`;;

let ht_scale_gate = new_definition
 `ht_scale_gate gs files =
    ht_bind (ht_read_spec gs)
      (\r. ht_scale_test (FST r) (SND r) (MAP (\bs. ht_scale_unpack bs 256) files))`;;
