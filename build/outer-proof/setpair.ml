(* Set up the two parent intervals and opposite deletion keys. *)
needs "../outer-proof/setopen.ml";;

let ht_setpair_mc = define_assert_from_elf "ht_setpair_mc" "../setpair.o"
 ([0x48;0x8b;0x87;0xc8;0x00;0x00;0x00;0x48;0x8b;0xaf;0xb8;0x00;
   0x00;0x00;0x4c;0x8b;0xb7;0xa0;0x00;0x00;0x00;0x4c;0x8b;0xbf;
   0xa8;0x00;0x00;0x00;0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x5a;
   0x4a;0x8b;0x3c;0xf0;0x4a;0x8b;0x4c;0xf0;0x08;0x4a;0x8b;0x34;
   0xf8;0x4e;0x8b;0x44;0xf8;0x08;0x48;0x8d;0x7c;0xfd;0x00;0x48;
   0x8d;0x4c;0xcd;0xf8;0x48;0x8d;0x74;0xf5;0x00;0x4e;0x8d;0x44;
   0xc5;0xf8;0x74;0x0c;0x49;0xc7;0xc6;0xfe;0xff;0xff;0xff;0x4d;
   0x89;0xf7;0xeb;0x18;0x4d;0x8b;0x30;0x4c;0x8b;0x39;0x47;0x8b;
   0x74;0xf2;0x04;0x47;0x8b;0x7c;0xfa;0x04;0x47;0x8b;0x34;0xb3;
   0x47;0x8b;0x3c;0xbb;0x66;0x49;0x0f;0x6e;0xc6]);;

let HT_SETPAIR_EXEC = X86_MK_EXEC_RULE ht_setpair_mc;;

let ht_setpair_frame = new_definition
 `ht_setpair_frame =
   MAYCHANGE [RIP;RAX;RBP;R14;R15;RDI;RSI;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_setpair_spec =
 `!pc ctx cells ends i j a b u v op.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ b < 2 EXP 61 /\ v < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_setpair_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = op /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (ht_cell ends i)) s = word a /\
          read (memory :> bytes64 (ht_cell ends (SUC i))) s = word(b+1) /\
          read (memory :> bytes64 (ht_cell ends j)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC j))) s = word(v+1))
     (\s. read RIP s = word(pc + (if op = word 90 then 88 else 76)) /\
          read RDI s = ht_cell cells a /\ read RCX s = ht_cell cells b /\
          read RSI s = ht_cell cells u /\ read R8 s = ht_cell cells v)
     ht_setpair_frame`;;

let HT_SETPAIR = prove
 (ht_setpair_spec,
  REWRITE_TAC[ht_cell;ht_setpair_frame;SOME_FLAGS;ARITH_RULE `8 * SUC i = 8*i+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word j:int64) = j /\ val(word(b+1):int64) = b+1 /\
                val(word(v+1):int64) = v+1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SETPAIR_EXEC (1--13) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 90` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SETPAIR_EXEC [14] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `8*(v+1)+18446744073709551608=8*v+18446744073709551616`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let ht_setdrop_frame = new_definition
 `ht_setdrop_frame =
   MAYCHANGE [RIP;R14;R15] ,, MAYCHANGE [ZMM0] ,, MAYCHANGE [events]`;;

let ht_setdrop_spec =
 `!del pc slots cache l r i j n k a b vec.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_setpair_mc /\
          read RIP s = word(pc + (if del then 88 else 76)) /\
          read YMM0 s = vec /\ read R10 s = slots /\ read R11 s = cache /\ read RCX s = l /\ read R8 s = r /\
          read (memory :> bytes64 l) s = i /\ read (memory :> bytes64 r) s = j /\
          read (memory :> bytes32 (word_add slots (word(8*val i+4)))) s = n /\
          read (memory :> bytes32 (word_add slots (word(8*val j+4)))) s = k /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx n:int64))))) s = a /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx k:int64))))) s = b)
     (\s. read RIP s = word(pc+117) /\
          word_zx (word_subword (read YMM0 s) (0,128):int128) =
            (if del then word_zx b else ht_nodrop) /\
          read R15 s = (if del then word_zx a else ht_nodrop))
     ht_setdrop_frame`;;

let HT_SETDROP = prove
 (ht_setdrop_spec,
  REWRITE_TAC[FORALL_BOOL_THM;ht_setdrop_frame;ht_nodrop] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_SETPAIR_EXEC (1--7);X86_STEPS_TAC HT_SETPAIR_EXEC (1--4)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
