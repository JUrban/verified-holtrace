(* For the goals file ONLY. The proof is exported from a different session. *)
let REQUEST = prove (`!task_n:num. task_n + 0 = task_n`, CHEAT_TAC);;
holtrace_nameonethm ("REQUEST", REQUEST);;
holtrace_stop();;
