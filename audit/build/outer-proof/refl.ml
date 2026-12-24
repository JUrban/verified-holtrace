(* REFL over a complete projection cache. *)
needs "../outer-proof/rb_return.ml";;
needs "../outer-proof/precache.ml";;

let ht_refl_mc = define_assert_from_elf "ht_refl_mc" "../refl.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x52;0x0f;0x85;0xde;0x00;
   0x00;0x00;0x48;0x8b;0x97;0xc8;0x00;0x00;0x00;0x48;0x8b;0x8f;
   0xb0;0x00;0x00;0x00;0x4c;0x8b;0x04;0xca;0x49;0x8d;0x40;0x01;
   0x48;0x39;0x44;0xca;0x08;0x0f;0x85;0xba;0x00;0x00;0x00;0x4c;
   0x8b;0x8f;0xb8;0x00;0x00;0x00;0x48;0x8b;0x57;0x78;0x48;0x8b;
   0x8f;0xa0;0x00;0x00;0x00;0x4c;0x8b;0x1c;0xca;0x49;0xc1;0xeb;
   0x20;0x4b;0x8b;0x0c;0xc1;0x48;0x8b;0x04;0xca;0x48;0x8b;0x57;
   0x40;0x48;0xc1;0xe8;0x20;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;
   0x48;0x8b;0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;
   0x83;0xfa;0x02;0x75;0x58;0x41;0x89;0xc1;0x41;0x81;0xe1;0xff;
   0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;
   0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x04;0x02;0x49;
   0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x75;0x2d;
   0x41;0x89;0xc0;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x48;0xc1;
   0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x48;0xff;0xc8;0x48;0xc1;
   0xe0;0x04;0x48;0x8b;0x04;0x02;0x48;0xc1;0xe8;0x1f;0x41;0xba;
   0x00;0x00;0x00;0x80;0x4c;0x39;0xd0;0x74;0x03;0x31;0xc0;0xc3;
   0x48;0x8b;0x97;0x00;0x01;0x00;0x00;0x42;0x8b;0x04;0x9a;0x42;
   0x3b;0x04;0x82;0x75;0x0c;0x42;0x3b;0x04;0x8a;0x75;0x06;0xb8;
   0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3]
  );;

let HT_REFL_EXEC = X86_MK_EXEC_RULE ht_refl_mc;;

let HT_REFL_EQUATION = BYTES_LOADED_SUBPROGRAM_RULE ht_refl_mc ht_equation_mc 85;;

let HT_REFL_ROUTE = prove
 (`!pc ctx op. ensures x86
     (\s. bytes_loaded s (word pc) ht_refl_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op)
     (\s. read RIP s = word(pc + (if op = word 82 then 14 else 236)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_REFL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 82` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_REFL_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_refl_offsets =
  subst [`ht_refl_mc`,`ht_rb_mc`;`14`,`24`;`47`,`57`;`85`,`95`;`233`,`321`];;

let HT_REFL_SHAPE = prove
 (ht_refl_offsets ht_rb_shape_spec,
  REWRITE_TAC[SOME_FLAGS;ht_boundary;ARITH_RULE `8*(n+1)=8*n+8`] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_REFL_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `stop:int64 = word_add start (word 1)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_REFL_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_REFL_LOAD = prove
 (ht_refl_offsets ht_rb_load_spec,
  REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word start:int64) = start /\ val(word left:int64) = left`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_REFL_EXEC (1--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_REFL_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_refl_mc /\ read RIP s = word(pc + 233) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_REFL_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let ht_refl_finish_spec =
 `!pc stack ctx ra cache id lhs rhs x l r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_refl_mc /\ read RIP s = word(pc + 204) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read R11 s = id /\ read R8 s = lhs /\ read R9 s = rhs /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          read (memory :> bytes32 (word_add cache (word(4 * val id)))) s = x /\
          read (memory :> bytes32 (word_add cache (word(4 * val lhs)))) s = l /\
          read (memory :> bytes32 (word_add cache (word(4 * val rhs)))) s = r)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ x = l /\ x = r))
     (MAYCHANGE [RIP;RSP;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_REFL_FINISH = prove
 (ht_refl_finish_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_REFL_EXEC [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC `x:int32 = l` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_REFL_EXEC [4;5];X86_STEPS_TAC HT_REFL_EXEC [4;5;6] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC `l:int32 = r` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_REFL_EXEC [6;7;8] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
