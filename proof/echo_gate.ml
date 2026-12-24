(* The appendix may redeclare syntax, repeat old claims by S with no
   substitutions, and finish with one reflexivity for the existing EOF
   interface. No C, A, D, X or other rule can occur in it. *)
needs "../../proof/scale_gate.ml";;

let ht_relative = new_recursive_definition num_RECURSION
 `(ht_relative 0 xs <=> T) /\
  (ht_relative (SUC n) xs <=>
     ~(xs = []) /\ HD xs = 45 /\
     ht_bind (ht_read_mag (TL xs))
       (\p. SOME(ht_relative n (SND p))) = SOME T)`;;

let ht_local_type = new_definition
 `ht_local_type line <=>
    if HD line = 98 then
      ht_bind (ht_read_mag (TL line))
        (\p. SOME(ht_relative (FST p) (SND p))) = SOME T
    else T`;;

let ht_local_term = new_definition
 `ht_local_term line <=>
    ht_relative (if HD line = 101 \/ HD line = 102 then 3 else 1) (TL line)`;;

let ht_echo_ref = new_definition
 `ht_echo_ref line <=>
    HD line = 83 /\ ~(line = []) /\
    ht_bind (ht_read_mag (TL line)) (\p. SOME(SND p = [])) = SOME T`;;

let ht_echo_syntax = new_definition
 `ht_echo_syntax line <=> ht_kind line = 1 \/ ht_kind line = 2 \/ ht_kind line = 3 \/
                           HD line = 83 \/ HD line = 82 \/ HD line = 68`;;

let ht_law_tail = new_definition
 `ht_law_tail line <=> ht_echo_syntax line /\ ~(HD line = 83)`;;

let ht_echo_rows = new_recursive_definition list_RECURSION
 `(ht_echo_rows [] src tys tms wait = NONE) /\
  (ht_echo_rows (CONS line lines) src tys tms wait =
    if line = [] then NONE
    else if wait then
      if line = [116;33] /\ ~(tms = []) then
        ht_bind (ht_echo_rows lines src tys tms F) (\ps. SOME(CONS (HD tms) ps))
      else NONE
    else if ht_kind line = 1 /\ ht_local_type line then
      ht_bind (ht_full_type src tys line)
        (\a. ht_echo_rows lines src (CONS a tys) tms F)
    else if ht_kind line = 2 /\ ht_local_term line then
      ht_bind (ht_full_term tys tms line)
        (\q. ht_echo_rows lines src tys (CONS q tms) F)
    else if ht_echo_ref line then ht_echo_rows lines src tys tms T
    else if (HD line = 82 /\ lines = [[116;33]]) \/
            (HD line = 68 /\ ALL ht_law_tail lines) then SOME []
    else NONE)`;;

let ht_echo_goal = new_definition
 `ht_echo_goal =
   let t = Abs (ht_user "p") Bool (Var (ht_user "p") Bool) in t === t`;;

(* requests-many and requests-arena use the original test below.
   For holtrace-goals, goals_basis in scripts/wide.py substitutes
   goals_test.ml for echo_test.ml in the private proof tree. It adds
   candidate basis spellings and checks a permutation of subset
   operator numbers against their names. The same script selects
   goals_sound.ml in echo_bridge.ml for this variant.
   The compiled instruction table must match src/goals.inc. *)
needs "../../proof/intro_test.ml";;
