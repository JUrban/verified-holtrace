let probe () =
  print_endline "BEGIN_REPLAY";
  let p,name = replay "../first-pruned.50" 72433 12852049 6739925 in
  require (List.length (axioms ()) = 3) "axioms";
  print_endline "REPLAY_OK";
  Kernel.print_thm p;
  print_endline "EXPORT_OK";;
probe ();;
