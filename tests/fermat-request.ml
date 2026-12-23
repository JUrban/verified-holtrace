(* An independent statement of the request. This session never loads
   the Fermat development. The proof file has to justify this X. *)
let REQUEST_FLT = prove
 (`!(n:num) (x:num) (y:num) (z:num).
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)`, CHEAT_TAC);;
holtrace_nameonethm ("REQUEST_FLT",REQUEST_FLT);;
holtrace_stop();;
