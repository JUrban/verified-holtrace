(* Run the pinned simulator's comparison on a fixed list. Reject traps,
   feature skips and incomplete runs. No result here enters a proof. *)
let ht_compare name (decoded,success) =
  if not success || cosim_take_skipped() <> [] ||
     exists is_numeral (dest_list decoded) then failwith ("mismatch or skip: "^name);
  Printf.printf "PASS %s %s\n%!" name (string_of_term decoded);;

let ht_test_cases () =
  Random.init 20261219;
  do_list (fun raw -> ht_compare "register"
    (cosimulate_instructions None 0 [raw])) iclasses_regreg;
  do_list (fun raw -> ht_compare "memory"
    (cosimulate_instructions (Some 0) 32 [raw])) iclasses_simplemem;
  do_list (fun (seq,n) -> ht_compare "branch"
    (cosimulate_instructions_steps (Some n) None 0 seq)) branch_iclasses;
  do_list (fun harness -> ht_compare "stack"
    (cosimulate_instructions (Some 1) 0 (harness()())))
    [cosimulate_push_harness;cosimulate_pop_harness];
  let seq,n = cosimulate_call_harness() in
  ht_compare "call" (cosimulate_instructions_steps (Some n) (Some 1) 0 seq);
  Printf.printf "FORMS_CHECKED %d\n%!"
    (length iclasses_regreg + length iclasses_simplemem + length branch_iclasses + 3);;

ht_test_cases();;
