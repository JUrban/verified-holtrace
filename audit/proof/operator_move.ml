(* The permutation acts on operator numbers, never on names, term
   variables or type variables. Only a tagged application uses a stamp.
   A function type which happens to look like a stamp is left alone. *)
needs "../../proof/scale_gate.ml";;

let ht_move_type = new_recursive_definition type_RECURSION
 `(ht_move_type vs (Tyvar x) = Tyvar x) /\
  (ht_move_type vs Bool = Bool) /\
  (ht_move_type vs Ind = Ind) /\
  (ht_move_type vs (Fun a b) =
     if a = Ind then
       Fun Ind (Fun (ht_swaps (MAP (\p. ht_stamp (FST p),ht_stamp (SND p)) vs)
                             (domain b))
                    (codomain (ht_move_type vs b)))
     else Fun (ht_move_type vs a) (ht_move_type vs b))`;;

let ht_move_term = new_recursive_definition term_RECURSION
 `(ht_move_term vs (Var n a) = Var n (ht_move_type vs a)) /\
  (ht_move_term vs (Equal a) = Equal (ht_move_type vs a)) /\
  (ht_move_term vs (Select a) = Select (ht_move_type vs a)) /\
  (ht_move_term vs (Comb s t) = Comb (ht_move_term vs s) (ht_move_term vs t)) /\
  (ht_move_term vs (Abs n a t) = Abs n (ht_move_type vs a) (ht_move_term vs t))`;;

let ht_move_entry = new_recursive_definition ht_entry_RECURSION
 `(ht_move_entry vs (HDefine n t) = HDefine n (ht_move_term vs t)) /\
  (ht_move_entry vs (HSubset n k a r xs p) =
     HSubset n (ht_swaps vs k) a r xs (ht_move_term vs p))`;;
