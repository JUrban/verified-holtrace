(* Legacy streaming test, loaded from echo_gate.ml. *)
let ht_echo_test = new_definition
 `ht_echo_test src qs ps words =
    let candidates = APPEND src ht_axiom_basis in
    let plan = REVERSE (MAP (ht_scale_choose candidates) (TL(TL(TL(TL words))))) in
    if ht_scale_guard src [] ht_echo_goal plan /\
       words = ht_scale_vectors ht_echo_goal plan /\
       ALL (\p. ht_in_language src p /\ EX (ht_discharge p) ps) qs
    then SOME(LENGTH qs) else NONE`;;

let ht_echo_gate = new_definition
 `ht_echo_gate gs files =
    ht_bind (ht_read_spec gs) (\r.
    if files = [] \/ HD files = [] \/ ~(HD(HD files) = 10) then NONE else
    ht_bind (ht_lines (TL(HD files))) (\ls.
    ht_bind (ht_echo_rows ls (FST r) [] [] F) (\ps.
      ht_echo_test (FST r) (SND r) ps (MAP (\bs. ht_scale_unpack bs 256) (TL files)))))`;;
