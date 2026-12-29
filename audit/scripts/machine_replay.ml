(* Compiled after open Hol_lib and benchmark/candle/identity.ml.
   Check the same bytes via the upstream HOLTrace restore worker. *)
let () =
  if Array.length Sys.argv <> 4 then failwith "usage: replay file name goal";
  let ic = open_in_bin Sys.argv.(3) in
  let target = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let before = axioms() in
  check_axioms();
  holtrace_link_hook := (fun _ -> failwith "unexpected import");
  print_endline "HOL_REPLAY_BEGIN";
  let start = Sys.time() in
  (* Do not create axioms. Allow new definitions and check every claim. *)
  holtrace_restore_worker (fun () -> 0.0) false true true [] Sys.argv.(1);
  let p = holtrace_restore_name2thm Sys.argv.(2) in
  if hyp p <> [] || ht_tm (concl p) <> target then failwith "unexpected closed statement";
  if axioms() <> before then failwith "axioms changed";
  check_axioms();
  Printf.printf "HOL_REPLAY_OK %s %.6f\n%!" Sys.argv.(2) (Sys.time() -. start);;
