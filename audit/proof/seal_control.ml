(* Reject before exhausting the visit budget or either workspace. *)
needs "../../proof/seal_write.ml";;

let ht_seal_room_spec =
 `!pc d upper wide. d <= 196608 /\ (if wide then 196607 else 196608) <= d /\
      (upper ==> ~wide)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\
          read RIP s = word(pc + (if upper then 118 else if wide then 266 else 331)) /\
          (if upper then read RCX s else read R14 s) = word d)
     (\s. read RIP s = word(pc+408)) ht_seal_ro`;;

let HT_SEAL_FULL = prove
 (ht_seal_room_spec,
  let run n =
    SUBGOAL_THEN (mk_neg(mk_binop `(<)` `d:num` n)) ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1;2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `upper:bool` THEN BOOL_CASES_TAC `wide:bool` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC]) THEN (run `196608` ORELSE run `196607`));;

let HT_SEAL_END = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+384) /\
          read R14 s = word 0)
     (\s. read RIP s = word(pc+411)) ht_seal_ro`,
  REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SEAL_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_ZERO = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+33) /\
          read RBP s = word 0)
     (\s. read RIP s = word(pc+408)) ht_seal_ro`,
  REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SEAL_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc + (if ok then 411 else 408)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
