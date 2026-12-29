let probe () =
  print_endline "BEGIN_REPLAY";
  let p,name = replay "../frame-identity.50" FRAMER_SIZES in
  require (hyp p = [] && ht_tm (concl p) = framer && name = "HT_FRAME_SUBROUTINE") "target";
  require (List.length (axioms ()) = 3) "axioms";
  print_endline "REPLAY_OK";
  Kernel.print_thm p;
  print_endline "EXPORT_OK";;
probe ();;
