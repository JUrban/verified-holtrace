(* The shared decision diagrams in the machine proofs are much too large
   to traverse as trees. Give selected Boolean subterms fresh variables.
   Each fold uses an ordinary equality ASSUMPTION. Eliminate all such
   hypotheses at both exits. No new axiom or constant is introduced. *)
let replay_dag_core define define_type plan file type_limit term_limit theorem_limit =
  let fd = open_in plan in
  let next () =
    let s = input_line fd in int_of_string (String.sub s 0 (String.length s - 1)) in
  let first = next () in
  let exit1 = next () in
  let exit2 = next () in
  let count = next () in
  let upcoming = ref (next ()) in
  let used = ref 0 in
  let folded = ref 0 in
  let closed = ref 0 in
  let defs = Array.make count (mk_var ("p",bool_ty), mk_var ("p",bool_ty)) in
  let fresh v = is_var v && String.get (fst (dest_var v)) 0 = ' ' in
  let lookup v =
    let name = fst (dest_var v) in
    let i = int_of_string (String.sub name 1 (String.length name - 1)) in
    let body,w = Array.get defs i in
    require (v = w && i < !used) "unknown abbreviation";
    body in
  let compact i tm =
    if i <> !upcoming then tm else
    let v = mk_var (" " ^ string_of_int (!used), bool_ty) in
    require (type_of tm = bool_ty) "expected Boolean";
    append_entry defs used (tm,v);
    upcoming := (if !used = count then -1 else next ());
    v in
  let rec convert x y =
    if x = y then REFL x else
    if fresh y then
      let body = lookup y in
      let law = ASSUME (mk_eq (body,y)) in
      if x = body then law else TRANS (convert x body) law
    else
      let f,a = dest_comb x in let g,b = dest_comb y in
      MK_COMB (convert f g,convert a b) in
  let ordinary h =
    if is_eq h then
      let lhs,rhs = dest_eq h in
      not (fresh rhs && lhs = lookup rhs)
    else true in
  (* Discharge in reverse order. No remaining body refers to v.
     INST turns body = v into body = body, so a proof of reflexivity
     suffices to remove the hypothesis by the usual PROVE_HYP rule. *)
  let rec discharge i p =
    if i < 0 then p else
    let body,v = Array.get defs i in
    let q =
      if List.mem (mk_eq (body,v)) (hyp p) then
        let r = REFL body in
        let instance = INST [body,v] p in
        EQ_MP (DEDUCT_ANTISYM_RULE r instance) r
      else p in
    discharge (i-1) q in
  let certify line s terms nt p =
    if line < first || exit2 < line then ordinary_claim line s terms nt p else
    let h,c = read_claim s terms nt in
    let q =
      if concl p = c then p else
        (folded := !folded + 1; EQ_MP (convert (concl p) c) p) in
    if line = exit1 || line = exit2 then
      let _ = print_endline ("CLOSING " ^ string_of_int line ^ " " ^ string_of_int (List.length (hyp q))) in
      require (!used = count && List.length (hyp q) = count && h = []) "exit hypotheses";
      let clean = discharge (!used - 1) q in
      require (hyp clean = []) "residual abbreviations";
      closed := !closed + 1;
      ordinary_claim line s terms nt clean
    else
      (check_claim h c (List.filter ordinary (hyp q)) (concl q); q) in
  let result =
    replay_core compact certify (fun name th -> ()) typed_axiom define define_type
      file type_limit term_limit theorem_limit in
  close_in fd;
  require (!used = count && !closed = 2) "incomplete abbreviation plan";
  print_endline ("ABBREVIATIONS " ^ string_of_int (!used) ^ " " ^
    string_of_int (!folded) ^ " " ^ string_of_int (!closed));
  result;;

let replay_dag plan =
  replay_dag_core (fun name t -> new_basic_definition t)
    (fun name a b rest ty r p -> new_basic_type_definition name (a,b) p) plan;;
