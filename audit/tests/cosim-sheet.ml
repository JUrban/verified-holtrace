(* The exact vector probe, with R10 pointing at the simulator's memory
   window. An optional store puts LF A or LF C at a chosen position.
   Clear the temporary address without changing the probe's flags. *)
let ht_compare_probe name setup =
  let before = [[0x4c;0x8d;0x54;0x24;0x20]] in  (* lea r10,[rsp+32] *)
  let after = [[0x41;0xba;0;0;0;0]] in           (* mov r10d,0 *)
  let code = before @ setup @ ht_probe_bytes @ after in
  let decoded,success = cosimulate_instructions (Some 1) 0 code in
  if not success || cosim_take_skipped() <> [] ||
     exists is_numeral (dest_list decoded) then failwith ("mismatch or skip: "^name);
  Printf.printf "PASS %s %s\n%!" name (string_of_term decoded);;

Random.init 20261224;;
ht_compare_probe "random" [];;
ht_compare_probe "even" [[0x66;0xc7;0x44;0x24;0x20;10;65]];;
ht_compare_probe "odd" [[0x66;0xc7;0x44;0x24;0x21;10;67]];;
ht_compare_probe "last" [[0x66;0xc7;0x44;0x24;0x2f;10;65]];;
print_endline "FORMS_CHECKED 4";;
