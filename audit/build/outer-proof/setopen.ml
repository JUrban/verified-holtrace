(* Locate the half-open interval of the candidate's hypotheses. *)
needs "../outer-proof/ranges.ml";;

let ht_setopen_mc = define_assert_from_elf "ht_setopen_mc" "../setopen.o"
 ([0x48;0x8b;0x87;0xc8;0x00;0x00;0x00;0x48;0x8b;0x8f;0xb0;0x00;
   0x00;0x00;0x4c;0x8b;0x87;0xb8;0x00;0x00;0x00;0x48;0x8b;0x14;
   0xc8;0x4c;0x8b;0x4c;0xc8;0x08;0x49;0x8d;0x14;0xd0;0x4f;0x8d;
   0x4c;0xc8;0xf8;0x4c;0x8b;0x57;0x78;0x4c;0x8b;0x9f;0x00;0x01;
   0x00;0x00;0x48;0x89;0xd6]);;

let HT_SETOPEN_EXEC = X86_MK_EXEC_RULE ht_setopen_mc;;

let ht_setopen_spec =
 `!pc ctx slots cache cells ends n u v.
    n < 2 EXP 64 /\ v < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_setopen_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          read (memory :> bytes64 (ht_cell ends n)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(v+1))
     (\s. read RIP s = word(pc+53) /\ read RDX s = ht_cell cells u /\
          read RSI s = ht_cell cells u /\ read R9 s = ht_cell cells v /\
          read R10 s = slots /\ read R11 s = cache)
     (MAYCHANGE [RIP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,, MAYCHANGE [events])`;;


let HT_SETOPEN = prove
 (ht_setopen_spec,
  REWRITE_TAC[ht_cell;ARITH_RULE `8 * SUC i = 8*i+8`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SETOPEN_EXEC (1--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(v+1):int64) = v+1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `8*(v+1)+18446744073709551608=8*v+18446744073709551616`] THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE]);;
