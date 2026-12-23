(* In the combined build a copied proof claim may also suggest a
   spelling of a basis equation. This is only a way to propose a row
   for ht_scale_choose. The same guard still checks standard meanings
   and exact coverage of every declaration in the specification. *)
needs "../../proof/scale_gate.ml";;

let ht_basis_entry = new_recursive_definition option_RECURSION
 `(ht_basis_entry NONE = HDefine "" (Equal Bool)) /\
  (ht_basis_entry (SOME p) = HDefine (FST p) (SND p))`;;

let ht_basis_suggestion = new_definition
 `ht_basis_suggestion p =
    ht_basis_entry
      (ht_bind (ht_dest_eq p) (\e.
       ht_bind (ht_var (FST e)) (\v.
         if FST v = "" then NONE
         else if HD (FST v) = HD "c" /\ MEM (TL(FST v)) ht_axiom_names
         then SOME (TL(FST v),SND e) else NONE)))`;;

let ht_goals_candidates = new_definition
 `ht_goals_candidates src ps =
    APPEND (APPEND src ht_axiom_basis) (MAP ht_basis_suggestion ps)`;;
