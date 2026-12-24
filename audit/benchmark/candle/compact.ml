(* Write closed kernel results as typed prefix terms. Accumulate fragments
   to avoid quadratic concatenation on long lists of instruction bytes. *)
let ht_emit tag th =
  let rec encode t rest =
    if is_comb t then
      let f,x = dest_comb t in "e"::encode f (encode x rest)
    else if is_abs t then
      let v,b = dest_abs t in "f"::encode v (encode b rest)
    else ht_tm t::rest in
  require (hyp th = []) "open context update";
  print_endline ("HT_EMIT " ^ tag ^ String.concat "" (encode (concl th) []));;

let ht_constant name t =
  let p = new_basic_definition t in
  ht_emit "C0:" p;
  p;;

let ht_subset name a b rest ty r p =
  let u,v = new_basic_type_definition name (a,b) p in
  ht_emit ("A0:" ^ ht_text name ^ ht_text a ^ ht_text b) v;
  u,v;;

let ht_finish p =
  List.iter (ht_emit "X") (List.rev (axioms ()));
  ht_emit "G" p;;
