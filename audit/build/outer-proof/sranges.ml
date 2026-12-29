(* The parent is selected by its absolute slot, regardless of archive length. *)
needs "../outer-proof/sopen.ml";;
needs "../outer-proof/triple.ml";;

let ht_sranges_mc = define_assert_from_elf "ht_sranges_mc" "../sranges.o"
 ([0x48;0x8b;0xbb;0xc8;0x00;0x00;0x00;0x48;0x8b;0xb3;0xb8;0x00;
   0x00;0x00;0x48;0x8b;0x83;0xa0;0x00;0x00;0x00;0x4c;0x8b;0x0c;
   0xc7;0x4c;0x8b;0x5c;0xc7;0x08;0x48;0x8b;0x83;0xb0;0x00;0x00;
   0x00;0x4c;0x8b;0x14;0xc7;0x4c;0x8b;0x74;0xc7;0x08;0x4e;0x8d;
   0x0c;0xce;0x4e;0x8d;0x14;0xd6;0x4e;0x8d;0x5c;0xde;0xf8;0x4e;
   0x8d;0x74;0xf6;0xf8;0x48;0x8b;0xbb;0xd8;0x00;0x00;0x00;0x48;
   0x8b;0xb3;0xf8;0x00;0x00;0x00]);;

let HT_SRANGES_EXEC = X86_MK_EXEC_RULE ht_sranges_mc;;

let ht_sranges_frame = new_definition
 `ht_sranges_frame = MAYCHANGE [RIP;RAX;RDI;RSI;R9;R10;R11;R14] ,, MAYCHANGE [events]`;;

let ht_sranges_spec =
 `!pc ctx cells ends base masks i n u v x y.
    i < 2 EXP 64 /\ n < 2 EXP 64 /\ u < 2 EXP 64 /\ x < 2 EXP 64 /\
    v < 2 EXP 61 /\ y < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sranges_mc /\ read RIP s = word pc /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 216))) s = base /\
          read (memory :> bytes64 (word_add ctx (word 248))) s = masks /\
          read (memory :> bytes64 (ht_cell ends i)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC i))) s = word(v+1) /\
          read (memory :> bytes64 (ht_cell ends n)) s = word x /\
          read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(y+1))
     (\s. read RIP s = word(pc+78) /\ read RDI s = base /\ read RSI s = masks /\
          ht_sl_regs (ht_cell cells u) (ht_cell cells x) (ht_cell cells v) (ht_cell cells y) s)
     ht_sranges_frame`;;

let HT_SRANGES = prove
 (ht_sranges_spec,
  REWRITE_TAC[ht_cell;ht_sranges_frame;ht_sl_regs;ARITH_RULE `8*SUC x = 8*x+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word n:int64) = n /\
                val(word u:int64) = u /\ val(word x:int64) = x`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SRANGES_EXEC (1--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[REWRITE_RULE[ht_cell] HT_TRIPLE_ADDR]);;
