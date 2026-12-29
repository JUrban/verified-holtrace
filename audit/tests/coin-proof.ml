(* Independent proof session. Reverse the order, change the binders and
   rename the type parameter of the function from A to B. *)
let coin_bij = new_type_definition "htcoin" ("mk_htcoin","dest_htcoin")
  (prove (`?b:bool. b = b`, EXISTS_TAC `T` THEN REFL_TAC));;
let COIN_EVAL = prove
 (`!(h:B->htcoin) z. mk_htcoin (dest_htcoin (h z)) = h z`,
  REWRITE_TAC[CONJUNCT1 coin_bij]);;
let COIN_INJECTIVE = prove
 (`!u v:htcoin. dest_htcoin u = dest_htcoin v ==> u = v`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `mk_htcoin`) THEN
  REWRITE_TAC[CONJUNCT1 coin_bij]);;
holtrace_nameonethm ("COIN_EVAL",COIN_EVAL);;
holtrace_nameonethm ("COIN_INJECTIVE",COIN_INJECTIVE);;
holtrace_stop();;
