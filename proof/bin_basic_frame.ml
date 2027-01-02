(* The only write during validation is the equation reader's private
   return address. The writer is entered by a tail transfer. *)
needs "../../proof/bin_basic_rows.ml";;

let ht_br_frame th =
  let frame = rand(concl(SPEC_ALL th)) in
  GEN_ALL(prove(vsubst [frame,`frame:x86state->x86state->bool`]
    `!s t. frame s t ==> ht_bin_preserve [] s t /\ read RSP t = read RSP s`,HT_BIN_PRESERVE_TAC));;

let HT_BR_ROUTE_KEEP = ht_br_frame HT_BR_ROUTE;;
let HT_BR_BETA_KEEP = ht_br_frame HT_BR_BETA;;
let HT_BR_SIDES_KEEP = ht_br_frame HT_BR_SIDES;;
let HT_BR_OUT_KEEP = ht_br_frame HT_BR_OUT;;
let HT_BR_FAIL_KEEP = ht_bin_preserve_rule HT_BR_FAIL ht_bi_nil;;
let HT_BR_ASSUME_KEEP = ht_bin_preserve_rule HT_BR_ASSUME `[(word_sub stack (word 8):int64,8)]`;;

let ht_br_space = new_definition
 `ht_br_space pc stack nodes nt kt <=>
    ALLPAIRS nonoverlapping
     [(word pc:int64,LENGTH ht_bin_basic_mc);(stack,8);(nodes,2147483648);(nt,536870912);
      (kt,2147483648)] [(word_sub stack (word 8),8)]`;;

let HT_BT_FRAME = prove
 (`!db live g sets m q kt s t ws.
    ht_bt_archive db live g sets m q (ht_bt_rows kt s) /\
    ht_bin_preserve ws s t /\ ALL (nonoverlapping (kt,2147483648)) ws
    ==> ht_bt_archive db live g sets m q (ht_bt_rows kt t)`,
  REWRITE_TAC[ht_bt_archive] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN HT_BIN_HAVE HT_BIN_LIVE THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 0 m q i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN REWRITE_TAC[ht_bt_rows] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ht_bin_slot kt i 0,4)) ws /\
    ALL (nonoverlapping (ht_bin_slot kt i 4,4)) ws /\
    ALL (nonoverlapping (ht_bin_slot kt i 8,4)) ws` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ht_bin_slot] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_BIN_SUBRANGE THEN
    EXISTS_TAC `2147483648` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let ht_br_stack = `[(word_sub stack (word 8):int64,8)]`;;

let HT_BR_RETURN = prove
 (`!pc stack nodes nt kt s t.
    ht_br_space pc stack nodes nt kt /\ bytes_loaded s (word pc) ht_bin_basic_mc /\
    ht_bin_preserve [(word_sub stack (word 8),8)] s t
    ==> bytes_loaded t (word pc) ht_bin_basic_mc /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_br_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
  MAP_EVERY EXISTS_TAC [ht_br_stack;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_br_keep th =
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP th));;

let HT_BR_UNCHANGED = prove
 (`!pc stack s t.
    bytes_loaded s (word pc) ht_bin_basic_mc /\ ht_bin_preserve [] s t
    ==> bytes_loaded t (word pc) ht_bin_basic_mc /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
  MAP_EVERY EXISTS_TAC [ht_bi_nil;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]);;
