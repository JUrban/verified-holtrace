(* The combined checker reads the same appendix in both stages.
   Use the original lines to check type names, and copied equations
   as candidates for alternate spellings of the axiom basis. *)
needs "../../proof/goals_basis.ml";;
needs "../../proof/echo_probe.ml";;
needs "../../proof/operator_move.ml";;

(* A prefix of unused type-variable rows a%k-j suggests transpositions.
   The proof uses only that their composition is a permutation fixing
   ind. Every name, equation and answer is still checked. *)
let ht_swap_cons = new_recursive_definition option_RECURSION
 `(ht_swap_cons NONE vs = []:(num#num)list) /\
  (ht_swap_cons (SOME p) vs = CONS p vs)`;;

let ht_goals_swaps = new_recursive_definition list_RECURSION
 `(ht_goals_swaps [] = []:(num#num)list) /\
  (ht_goals_swaps (CONS l ls) =
    if ~(l = []) /\ HD l = 97 /\ ~(TL l = []) /\ HD(TL l) = 37 then
      let r = ht_bind (ht_read_mag (TL(TL l))) (\p.
              if SND p = [] then NONE else
              ht_bind (ht_read_mag (TL(SND p))) (\q. SOME(FST p,FST q))) in
      ht_swap_cons r (ht_goals_swaps ls)
    else [])`;;

let ht_echo_test = new_definition
 `ht_echo_test orig src qs ps words ls vs =
    let candidates = ht_goals_candidates src ps in
    let plan = REVERSE (MAP (ht_scale_choose candidates) (TL(TL(TL(TL words))))) in
    if ht_probe_guard ls src ht_echo_goal plan /\
       words = ht_scale_vectors ht_echo_goal plan /\
       ht_swaps vs 0 = 0 /\ ht_standard_meanings orig /\
       ALL (\p. ht_in_language orig p /\
                let t = ht_move_term vs p in
                ht_in_language src t /\ EX (ht_discharge t) ps) qs
    then SOME(LENGTH qs) else NONE`;;

let ht_echo_gate = new_definition
 `ht_echo_gate gs files =
    ht_bind (ht_read_spec gs) (\r.
    if files = [] \/ HD files = [] \/ ~(HD(HD files) = 10) then NONE else
    ht_bind (ht_lines (TL(HD files))) (\ls.
    let vs = ht_goals_swaps ls in
    let src = MAP (ht_move_entry vs) (FST r) in
    ht_bind (ht_echo_rows ls src [] [] F) (\ps.
      ht_echo_test (FST r) src (SND r) ps
        (MAP (\bs. ht_scale_unpack bs 256) (TL files)) ls vs)))`;;

(* Factor repeated closed values out of the two literal lists. This
   keeps the generated program within the original VM's 9,467 rows. *)
let ht_bool_arrow = new_definition `ht_bool_arrow = Fun Bool Bool`;;
let ht_bool_equality = new_definition `ht_bool_equality = Equal Bool`;;

let ht_goals_rules =
  let basis = ht_language_compute [ht_axiom_basis;ht_axiom_names;ht_flt_plan] `ht_axiom_basis` in
  [ht_bool_arrow;ht_bool_equality] @
  map (PURE_REWRITE_RULE[GSYM ht_bool_arrow;GSYM ht_bool_equality]) [basis;ht_flt_axioms] @
  flat (map (CONJUNCTS o SPEC_ALL)
    [ht_goals_swaps;ht_swap_cons;ht_move_type;ht_move_term;ht_move_entry]) @
  [SPEC_ALL ht_goals_candidates; SPEC_ALL ht_basis_suggestion;
     SPEC_ALL ht_probe_guard; SPEC_ALL ht_probe_head; SPEC_ALL HT_PROBE_EVAL]
  @ CONJUNCTS (SPEC_ALL ht_basis_entry) @ CONJUNCTS (SPEC_ALL ht_probe_entry)
  @ [CONJUNCT1 ht_probe;REWRITE_RULE[APPEND] (CONJUNCT2 ht_probe)];;
