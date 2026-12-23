(* Share repeated closed constructor trees in the axiom data. Each
   sharing step introduces a definition and rewrites its uses by a
   theorem. Only the resulting equations reach the assembler. *)
needs "../../proof/binder_general.ml";;
needs "../../proof/rq_link.ml";;
needs "../../proof/reader_scope.ml";;
needs "../../proof/reader_series.ml";;

let ht_closed_literals =
  [ht_language_compute [ht_axiom_basis;ht_axiom_names;ht_flt_plan] `ht_axiom_basis`;
   ht_flt_axioms;ht_axiom_names];;
let ht_repeated args =
  let counts = Hashtbl.create 100 in
  let rec size t =
    let k = if can dest_char t || is_numeral t then 1
            else 1 + itlist (+) (map size (snd(strip_comb t))) 0 in
    if k > 1 then
     (let n = try snd(Hashtbl.find counts t) with Not_found -> 0 in
      Hashtbl.replace counts t (k,n+1));k in
  do_list (fun tm -> ignore(size tm)) args;
  sort (fun (n,a) (m,b) -> n < m || n = m && compare a b < 0)
     (Hashtbl.fold (fun t (k,n) l -> if n>1 then ((k,n),t)::l else l) counts []);;

let ht_common_defs =
  let rec build n ds = function
    [] -> rev ds
  | (_,t)::ts ->
    let th = new_definition(mk_eq(mk_var("ht_literal_" ^ string_of_int n,type_of t),t)) in
    build (n+1) (th::ds) ts in
  build 0 [] (ht_repeated (map (rhs o concl) ht_closed_literals));;
let ht_const_rules defs =
  let rec build ds = function
    [] -> []
  | th::ts -> PURE_REWRITE_RULE ds th::build (GSYM th::ds) ts in
  build [] (defs @ ht_closed_literals);;

let ht_binder_rules =
  ht_const_rules ht_common_defs @
  flat (map (CONJUNCTS o SPEC_ALL)
    [ht_binder_requests;ht_familiar;ht_binder_match;ht_body;ht_set_body]);;

let ht_reader_rules =
  ht_reader_scope (ht_series_rules @ ht_binder_rules @ rq_source_rules);;
