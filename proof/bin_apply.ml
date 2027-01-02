(* The shared application constructor in fast/apply.S. The caller has
   checked both slot numbers and chosen a fresh destination. The routine
   checks the function tag and argument type, computes the result type
   and writes the node with its free-variable summary. *)
needs "x86/proofs/base.ml";;

let ht_bin_apply_mc = define_assert_from_elf "ht_bin_apply_mc" "../bin_apply.o"
 [0x8b;0x04;0x8e;0x46;0x8b;0x14;0x86;0x48;0xc1;0xe0;0x04;
  0x83;0x3c;0x02;0x04;0x75;0x45;0x44;0x39;0x54;0x02;0x08;0x75;0x3e;
  0x8b;0x44;0x02;0x0c;0x48;0x89;0xca;0x4d;0x89;0xc2;0x48;0xc1;0xe2;0x04;
  0x49;0xc1;0xe2;0x04;0x4c;0x8b;0x5c;0x17;0x08;0x4e;0x0b;0x5c;0x17;0x08;
  0x42;0x89;0x04;0x8e;0x49;0xc1;0xe1;0x04;0x81;0xc9;0x00;0x00;0x00;0x60;
  0x42;0x89;0x0c;0x0f;0x46;0x89;0x44;0x0f;0x04;0x4e;0x89;0x5c;0x0f;0x08;
  0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3];;

let HT_BIN_APPLY_EXEC = X86_MK_EXEC_RULE ht_bin_apply_mc;;

let ht_bin_slot = new_definition
 `ht_bin_slot base (i:int32) k:int64 = word_add base (word(16 * val i + k))`;;

let ht_bin_index = new_definition
 `ht_bin_index base (i:int32):int64 = word_add base (word(4 * val i))`;;

let ht_bin_apply_spec =
 `!pc stack ra nodes nt types x y z tx ty op a b fx fy.
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_apply_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_apply_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes32 (ht_bin_index nt x)) s = tx /\
          read (memory :> bytes32 (ht_bin_index nt y)) s = ty /\
          read (memory :> bytes32 (ht_bin_slot types tx 0)) s = op /\
          read (memory :> bytes32 (ht_bin_slot types tx 8)) s = a /\
          read (memory :> bytes32 (ht_bin_slot types tx 12)) s = b /\
          read (memory :> bytes64 (ht_bin_slot nodes x 8)) s = fx /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if op = word 4 /\ a = ty then
             read RAX s = word 1 /\
             read (memory :> bytes32 (ht_bin_index nt z)) s = b /\
             read (memory :> bytes32 (ht_bin_slot nodes z 0)) s = word_or x (word 0x60000000) /\
             read (memory :> bytes32 (ht_bin_slot nodes z 4)) s = y /\
             read (memory :> bytes64 (ht_bin_slot nodes z 8)) s = word_or fx fy
           else read RAX s = word 0))
     (MAYCHANGE [RIP;RSP;RAX;RCX;RDX;R9;R10;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
      MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)])`;;

let HT_BIN_ADDR = prove
 (`(!x:int32. val(word_zx x:int64) = val x) /\
   (!x:int32. val(word_shl (word_zx x:int64) 4) = 16 * val x) /\
   (!x:int32. word_zx (word_zx x:int64):int32 = x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THENL
   [SIMP_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH];
    SIMP_TAC[VAL_WORD_SHL;VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH] THEN
    MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    CONV_TAC WORD_BLAST]);;

let HT_BIN_INDEX_RAW = prove
 (`!base i. ht_bin_index base i = word_add base (word(4 * val(word_zx i:int64)))`,
  REWRITE_TAC[ht_bin_index;HT_BIN_ADDR]);;
let HT_BIN_SLOT_RAW = prove
 (`!base i k. ht_bin_slot base i k = word_add base
             (word(1 * val (word_shl (word_zx i:int64) 4) + k))`,
  REWRITE_TAC[ht_bin_slot;HT_BIN_ADDR;MULT_CLAUSES]);;

let HT_BIN_APPLY_RAW = prove
 (ht_bin_apply_spec,
  REWRITE_TAC[fst HT_BIN_APPLY_EXEC;C_ARGUMENTS;HT_BIN_INDEX_RAW;HT_BIN_SLOT_RAW;ADD_CLAUSES;
              SOME_FLAGS;ALLPAIRS;ALL] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIN_APPLY_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[last(CONJUNCTS HT_BIN_ADDR);VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int32 = word 4` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_BIN_APPLY_EXEC [6;7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_BIN_APPLY_EXEC [6;7] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[last(CONJUNCTS HT_BIN_ADDR);VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `a:int32 = ty` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_BIN_APPLY_EXEC [8;9] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_BIN_APPLY_EXEC (8--22) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[HT_BIN_ADDR;MULT_CLAUSES]);;
