let probe () =
  print_endline "BEGIN_REPLAY";
  let p,name = replay "../flt/run/seg.0001.50" 97531 20114456 11161282 in
  require (List.length (axioms ()) = 3) "axioms";
  print_endline "REPLAY_OK";
  Kernel.print_thm p;
  print_endline "EXPORT_OK";;
probe ();;
