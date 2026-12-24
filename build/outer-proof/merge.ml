(* Compare a claimed sorted projection list to a union with two optional deletions. *)
needs "../outer-proof/claim_insert.ml";;

let ht_merge_mc = define_assert_from_elf "ht_merge_mc" "../merge.o"
 ([0x44;0x8b;0x0f;0x44;0x8b;0x16;0x41;0x39;0xc9;0x74;0x27;0x45;
   0x39;0xc2;0x74;0x28;0x44;0x89;0xc8;0x45;0x39;0xca;0x41;0x0f;
   0x42;0xc2;0x3b;0x02;0x75;0x20;0x83;0xf8;0xff;0x74;0x1e;0x48;
   0x83;0xc2;0x04;0x45;0x39;0xca;0x77;0x06;0x72;0x0a;0x48;0x83;
   0xc6;0x04;0x48;0x83;0xc7;0x04;0xeb;0xc8;0x48;0x83;0xc6;0x04;
   0xeb;0xc2;0x31;0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3]);;

let HT_MERGE_EXEC = X86_MK_EXEC_RULE ht_merge_mc;;

let ht_merge_frame = new_definition
 `ht_merge_frame =
    MAYCHANGE [RIP;RAX;R9;R10;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_merge_next = new_definition
 `ht_merge_next pc l r q s <=>
    read RIP s = word pc /\ read RDI s = l /\ read RSI s = r /\ read RDX s = q`;;

let ht_merge_step_spec =
 `!pc l r q x y a b c.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_merge_mc /\ ht_merge_next pc l r q s /\
          read RCX s = word_zx (x:int32) /\ read R8 s = word_zx (y:int32) /\
          read (memory :> bytes32 l) s = a /\ read (memory :> bytes32 r) s = b /\
          read (memory :> bytes32 q) s = c)
     (\s. if a = x then ht_merge_next pc (word_add l (word 4)) r q s
          else if b = y then ht_merge_next pc l (word_add r (word 4)) q s
          else if ~((if val b < val a then b else a) = c) then read RIP s = word(pc+62)
          else if c = word 4294967295 then read RIP s = word(pc+65)
          else ht_merge_next pc
                 (if val b < val a then l else word_add l (word 4))
                 (if val a < val b then r else word_add r (word 4))
                 (word_add q (word 4)) s)
     ht_merge_frame`;;

let HT_MERGE_ZX = WORD_BLAST `!x:int32. (word_zx (word_zx x:int64):int32) = x`;;

let HT_MERGE_CF = prove
 (`!a b:int32. ~(&(val a) - &(val b):int = &(val (word_sub a b))) <=> val a < val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `val(b:int32) <= val(a:int32)` THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_CASES;INT_OF_NUM_SUB];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    MP_TAC(SPEC `val (word_sub a b:int32)` INT_POS) THEN INT_ARITH_TAC]);;

let HT_MERGE_STEP = prove
 (ht_merge_step_spec,
  REWRITE_TAC[ht_merge_frame;ht_merge_next;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MERGE_EXEC [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC `a:int32 = x` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MERGE_EXEC [4] THENL
   [X86_STEPS_TAC HT_MERGE_EXEC [5;6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_MERGE_EXEC [5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC `b:int32 = y` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MERGE_EXEC [6] THENL
   [X86_STEPS_TAC HT_MERGE_EXEC [7;8] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_MERGE_EXEC [7;8;9;10] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_MERGE_CF]) THEN
  ASM_CASES_TAC `(if val(b:int32) < val(a:int32) then b else a) = c` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MERGE_EXEC [11] THENL
   [ALL_TAC;ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_MERGE_EXEC [12] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX;HT_MERGE_CF]) THEN
  ASM_CASES_TAC `c:int32 = word 4294967295` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MERGE_EXEC [13] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_MERGE_EXEC [14;15] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX;HT_MERGE_CF]) THEN
  UNDISCH_TAC `(if val(b:int32) < val(a:int32) then b else a) = c` THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `val(a:int32) < val(b:int32)` THENL
   [SUBGOAL_THEN `~(val(b:int32) < val(a:int32)) /\ ~(b = a)`
     (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THENL
     [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_MERGE_EXEC [16;17;18] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `val(b:int32) < val(a:int32)` THENL
     [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
      X86_STEPS_TAC HT_MERGE_EXEC [16;17;18;19] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `b:int32 = a` SUBST_ALL_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
      X86_STEPS_TAC HT_MERGE_EXEC [16;17;18;19;20] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]]);;
