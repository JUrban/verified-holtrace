(* Read the typed slots used by ABS. *)
needs "../outer-proof/absequal.ml";;

let ht_absload_mc = define_assert_from_elf "ht_absload_mc" "../absload.o"
 ([0x4c;0x8b;0x87;0xc8;0x00;0x00;0x00;0x4c;0x8b;0x8f;0xb8;0x00;
   0x00;0x00;0x4c;0x8b;0x57;0x78;0x48;0x8b;0x8f;0xa0;0x00;0x00;
   0x00;0x4c;0x8b;0x9f;0xa8;0x00;0x00;0x00;0x48;0x8b;0x87;0xb0;
   0x00;0x00;0x00;0x49;0x8b;0x0c;0xca;0x48;0xc1;0xe9;0x20;0x4f;
   0x8b;0x5c;0xd8;0x08;0x49;0x8b;0x44;0xc0;0x08;0x4f;0x8b;0x5c;
   0xd9;0xf8;0x49;0x8b;0x44;0xc1;0xf8;0x4f;0x8b;0x1c;0xda;0x49;
   0x8b;0x04;0xc2;0x48;0x8b;0x57;0x40]);;

let HT_ABSLOAD_EXEC = X86_MK_EXEC_RULE ht_absload_mc;;

let ht_absload_frame = new_definition
 `ht_absload_frame = MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9;R10;R11] ,,
                     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_absload_spec =
 `!pc ctx slots cells ends mb i j n vb v y z a b c.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ n < 2 EXP 64 /\
    vb < 2 EXP 61 /\ v < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_absload_mc /\ read RIP s = word pc /\ read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (ht_cell ends (SUC j))) s = word(vb+1) /\
          read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(v+1) /\
          read (memory :> bytes64 (ht_cell cells vb)) s = y /\
          read (memory :> bytes64 (ht_cell cells v)) s = z /\
          read (memory :> bytes64 (ht_cell slots i)) s = a /\
          read (memory :> bytes64 (ht_cell slots (val y))) s = b /\
          read (memory :> bytes64 (ht_cell slots (val z))) s = c)
     (\s. read RIP s = word(pc+79) /\ read RAX s = c /\ read RCX s = word_ushr a 32 /\ read R11 s = b /\
          read RDX s = mb)
     ht_absload_frame`;;

let HT_ABSLOAD = prove
 (ht_absload_spec,
  REWRITE_TAC[ht_cell;ht_absload_frame;SOME_FLAGS;ARITH_RULE `8*SUC x = 8*x+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word j:int64) = j /\ val(word n:int64) = n`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  let addr = REWRITE_RULE[ht_cell] HT_TRIPLE_ADDR in
  MAP_EVERY (fun v -> MP_TAC(SPECL [`cells:int64`;v] addr) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (fun th ->
          RULE_ASSUM_TAC (REWRITE_RULE[GSYM th]))]) [`vb:num`;`v:num`] THEN
  X86_STEPS_TAC HT_ABSLOAD_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
