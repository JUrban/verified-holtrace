(* Specification session only. Each bare CHEAT_TAC emits one request. *)
let coin_bij = new_type_definition "htcoin" ("mk_htcoin","dest_htcoin")
  (prove (`?b:bool. b = b`, EXISTS_TAC `T` THEN REFL_TAC));;
let COIN_INJECTIVE = prove
 (`!x y:htcoin. dest_htcoin x = dest_htcoin y ==> x = y`, CHEAT_TAC);;
let COIN_EVAL = prove
 (`!(f:A->htcoin) x. mk_htcoin (dest_htcoin (f x)) = f x`, CHEAT_TAC);;
holtrace_nameonethm ("COIN_INJECTIVE",COIN_INJECTIVE);;
holtrace_nameonethm ("COIN_EVAL",COIN_EVAL);;
holtrace_stop();;
