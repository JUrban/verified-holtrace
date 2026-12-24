(* The stream reader receives the exact C and A records copied out
   of the proof by the byte loop. Compare both namespaces. In particular
   a type can be shared even if both conversion functions changed. *)
needs "../../proof/intro_test.ml";;
needs "../../proof/sheet.ml";;

let ht_sheet_skip = new_definition
 `ht_sheet_skip xs =
    if xs = [] then NONE else if ~(ht_short(HD xs) = 0) then SOME(TL xs)
    else ht_bind (ht_read_mag (if HD xs = 45 then TL xs else xs))
                 (\q. SOME(SND q))`;;

let ht_sheet_add = new_definition
 `ht_sheet_add l ns =
    ht_bind (ht_sheet_skip (TL l)) (\u.
      if HD l = 67 then SOME(CONS (MAP ht_char u) (FST ns),SND ns)
      else ht_bind (ht_sheet_skip u) (\v.
           ht_bind (ht_sheet_skip v) (\w.
           ht_bind (ht_descriptor w) (\xs.
           SOME(CONS (HD(TL xs)) (CONS (HD(TL(TL xs))) (FST ns)),
                CONS (HD xs) (SND ns))))))`;;

let ht_sheet_names = new_recursive_definition list_RECURSION
 `(ht_sheet_names [] = SOME([]:string list,[]:string list)) /\
  (ht_sheet_names (CONS l ls) = ht_bind (ht_sheet_names ls) (ht_sheet_add l))`;;

let ht_sheet_has = new_recursive_definition ht_entry_RECURSION
 `(ht_sheet_has ns (HDefine n t) <=> MEM n (FST ns)) /\
  (ht_sheet_has ns (HSubset name k a r vs p) <=>
     MEM name (SND ns) \/ MEM a (FST ns) \/ MEM r (FST ns))`;;

let ht_sheet_cover = new_definition
 `ht_sheet_cover plan ns <=>
    ALL (\n. MEM n (MAP FST (ht_symbols plan)) \/ ~MEM n (FST ns)) ht_axiom_names`;;

let ht_sheet_test = new_definition
 `ht_sheet_test orig kept src qs ps words ls vs names =
    let ws = TL(TL(TL(TL words))) in
    let terms = if MEM [97;35] ls then
                  ht_suggestions (ht_echo_rows (ht_spell_rows ls) src [] [] F) else ps in
    let picked = MAP (ht_spell ws terms) src in
    let candidates = MAP (\d. (ht_anchor_words d,d))
                         (APPEND picked (MAP (ht_spell ws terms) ht_axiom_basis)) in
    let plan = REVERSE (MAP (ht_spell_choose candidates) ws) in
    if ht_probe_guard ls picked ht_echo_goal plan /\ ht_sheet_cover plan names /\
       words = ht_scale_vectors ht_echo_goal plan /\
       ht_swaps vs 0 = 0 /\ ht_standard_meanings orig /\ ht_signature kept /\
       ALL (\p. ht_in_language kept p /\
                let t = ht_move_term vs p in
                ht_in_language picked t /\ EX (ht_discharge t) ps) qs
    then SOME(LENGTH qs) else NONE`;;

let ht_sheet_gate = new_definition
 `ht_sheet_gate gs files =
    ht_bind (ht_read_spec gs) (\r.
    if files = [] \/ HD files = [] \/ ~(HD(HD files) = 10) then NONE else
    ht_bind (ht_lines (TL(HD files))) (\ls.
    ht_bind (ht_lines (HD(TL files))) (\rows.
    ht_bind (ht_sheet_names rows) (\names.
    let vs = ht_goals_swaps ls in
    let kept = FILTER (ht_sheet_has names) (FST r) in
    let src = MAP (ht_move_entry vs) kept in
    ht_bind (ht_echo_rows ls src [] [] F) (\ps.
      ht_sheet_test (FST r) kept src (SND r) ps
        (MAP (\bs. ht_scale_unpack bs 256) (TL(TL files))) ls vs names)))))`;;

let ht_sheet_rules =
  map SPEC_ALL [ht_sheet_test;ht_sheet_skip;ht_sheet_add;ht_sheet_cover] @
  CONJUNCTS (SPEC_ALL ht_sheet_names) @ CONJUNCTS (SPEC_ALL ht_sheet_has);;
