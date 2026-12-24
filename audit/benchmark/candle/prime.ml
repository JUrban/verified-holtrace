let probe () =
  print_endline "BEGIN_REPLAY";
  let p,name = replay "../prime.50" 597 176338 91068 in
  require (hyp p = [] && ht_tm (concl p) = prime && name = "ONE_OR_PRIME") "target";
  require (List.length (axioms ()) = 3) "axioms";
  print_endline "REPLAY_OK";
  Kernel.print_thm p;
  print_endline "EXPORT_OK";;
probe ();;
