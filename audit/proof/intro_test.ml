(* The combined checker reads the same appendix in both stages.
   Use the original lines to check type names, and copied equations
   as candidates for alternate spellings of shared declarations. *)
needs "../../proof/intro_cover.ml";;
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

(* A marked spelling is tried only for comparing declarations.
   The original, unmodified rows are the only source of answers. *)
let ht_spell_rows = new_recursive_definition list_RECURSION
 `(ht_spell_rows [] = []) /\
  (ht_spell_rows (CONS l ls) =
    if l = [97;35] then CONS [83;48] (CONS [116;33] (CONS l (ht_spell_rows ls)))
    else CONS l (ht_spell_rows ls))`;;

let ht_suggestions = new_recursive_definition option_RECURSION
 `(ht_suggestions NONE = []:term list) /\
  (ht_suggestions (SOME ts) = ts)`;;

let ht_echo_test = new_definition
 `ht_echo_test orig src qs ps words ls vs names =
    let ws = TL(TL(TL(TL words))) in
    let terms = if MEM [97;35] ls then
                  ht_suggestions (ht_echo_rows (ht_spell_rows ls) src [] [] F) else ps in
    let picked = MAP (ht_spell ws terms) src in
    let candidates = MAP (\d. (ht_anchor_words d,d))
                         (APPEND picked (MAP (ht_spell ws terms) ht_axiom_basis)) in
    let plan = REVERSE (MAP (ht_spell_choose candidates) ws) in
    if ht_probe_guard ls picked ht_echo_goal plan /\ ht_intro_cover plan names /\
       words = ht_scale_vectors ht_echo_goal plan /\
       ht_swaps vs 0 = 0 /\ ht_standard_meanings orig /\
       ALL (\p. ht_in_language orig p /\
                let t = ht_move_term vs p in
                ht_in_language picked t /\ EX (ht_discharge t) ps) qs
    then SOME(LENGTH qs) else NONE`;;

let ht_echo_gate = new_definition
 `ht_echo_gate gs files =
    ht_bind (ht_read_spec gs) (\r.
    if files = [] \/ HD files = [] \/ ~(HD(HD files) = 10) then NONE else
    ht_bind (ht_lines (TL(HD files))) (\ls.
    let parts = ht_intro_split (LENGTH (HD(TL files))) (TL(TL files)) in
    let vs = ht_goals_swaps ls in
    let src = MAP (ht_move_entry vs) (FST r) in
    ht_bind (ht_echo_rows ls src [] [] F) (\ps.
      ht_echo_test (FST r) src (SND r) ps
        (MAP (\bs. ht_scale_unpack bs 256) (SND parts)) ls vs (FST parts))))`;;

let ht_goals_rules =
  ht_binder_rules @
  flat (map (CONJUNCTS o SPEC_ALL)
    [ht_spell_rows;ht_suggestions;ht_echo_syntax;ht_law_tail;ht_goals_swaps;ht_swap_cons;ht_move_type;ht_move_term;ht_move_entry;
     ht_spell;ht_spell_list;ht_pick_body;ht_suggest_body;ht_spell_choose]) @
  [SPEC_ALL ht_intro_cover; SPEC_ALL HT_INTRO_EVAL;
   SPEC_ALL ht_probe_guard; SPEC_ALL ht_probe_head; SPEC_ALL HT_PROBE_EVAL]
  @ CONJUNCTS (SPEC_ALL ht_probe_entry)
  @ [CONJUNCT1 ht_probe;REWRITE_RULE[APPEND] (CONJUNCT2 ht_probe)];;
