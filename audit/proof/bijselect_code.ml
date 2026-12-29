(* The pending value is 2 for A and 3+i for D. Decoding it
   yields a row and flag, independent of the term slot index. *)
needs "../../proof/dread.ml";;

let ht_bijselect_mc = define_assert_from_elf "ht_bijselect_mc" "../bijselect.o"
 ([0x48;0x8b;0x73;0x78;0x48;0x8b;0x04;0xc6;0x4c;0x8b;0xb3;0xe0;
   0x01;0x00;0x00;0x48;0x8b;0x8b;0x88;0x01;0x00;0x00;0x48;0x83;
   0xe9;0x02;0x74;0x0f;0x48;0xff;0xc9;0x48;0xc1;0xe1;0x06;0x49;
   0x01;0xce;0xb9;0x01;0x00;0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijclaim_mc))));;

let ht_bs_code =
  let bs = fst(chop_list 43 (dest_list(rhs(concl ht_bijselect_mc)))) in
  new_definition (mk_eq(`ht_bs_code:byte list`,mk_list(bs,`:byte`)));;

let HT_BS_EXEC = X86_MK_EXEC_RULE ht_bs_code;;
let HT_BS_CODE = REWRITE_RULE[ADD_CLAUSES] (BYTES_LOADED_SUBPROGRAM_RULE ht_bijselect_mc ht_bs_code 0);;
let HT_BS_TAIL = BYTES_LOADED_SUBPROGRAM_RULE ht_bijselect_mc ht_bijclaim_mc 43;;

let ht_bs_changes = new_definition
 `ht_bs_changes = MAYCHANGE [RIP;RAX;R14;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BS_KEEP = prove
 (`!s t. ht_bs_changes s t ==> ht_dh_post s t /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_bs_changes;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_bs_select_spec =
 `!pc ctx q slot slots packed rep i.
    slot < 2 EXP 64 /\ 3+i < 2 EXP 64 /\ (rep \/ i = 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bs_code /\ read RIP s = word pc /\
          read RBX s = ctx /\ read RAX s = word slot /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add slots (word(8*slot)))) s = packed /\
          read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
          read (memory :> bytes64 (word_add ctx (word 392))) s =
            (if rep then word(3+i) else word 2))
     (\s. read RIP s = word(pc+43) /\ read RAX s = packed /\
          read R14 s = word_add q (word(64*i)) /\ read RCX s = if rep then word 1 else word 0)
     ht_bs_changes`;;

let HT_BS_SELECT = prove
 (ht_bs_select_spec,
  REWRITE_TAC[ht_bs_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `rep:bool` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `val(word slot:int64) = slot` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_BS_EXEC (1--5) THEN
    SUBGOAL_THEN `~(word(3+i):int64 = word 2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;ASSUME `~(word(3+i):int64 = word 2)`]) THEN
    X86_STEPS_TAC HT_BS_EXEC (6--10) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE;
    X86_STEPS_TAC HT_BS_EXEC (1--6) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0]]);;
