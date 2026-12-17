(* Read each byte of a proposed static table and reconstruct its symbolic
   row. Check equality to the row proved in HOL for every possible state.
   No theorem is read from disk. *)
let ht_check_table file =
  let ic = open_in_bin file in
  if in_channel_length ic <> 65536 then failwith "table length";
  Array.iteri (fun q th ->
    let row = Array.init 256 (fun _ -> input_byte ic) in
    let b = `b:byte` in
    let cells = filter (fun c -> row.(c) <> 0) (0--255) in
    let rhs = itlist (fun c z ->
      mk_cond(mk_eq(b,ht_byte c),ht_byte row.(c),z)) cells (ht_byte 0) in
    let lhs = list_mk_comb(`ht_next`,[ht_byte q;b]) in
    let expected = mk_forall(b,mk_eq(lhs,rhs)) in
    if not (aconv (concl th) expected && hyp th = []) then
      failwith ("mismatched transition row " ^ string_of_int q))
    ht_row_thms;
  close_in ic;;
