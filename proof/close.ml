(* Inspect the free-variable mask and the node tag before a recursive close. *)
needs "../../proof/lintern.ml";;
needs "../../proof/goal_terms.ml";;

let ht_close_mc = define_assert_from_elf "ht_close_mc" "../close.o"
 ([0x48;0x8b;0x47;0x20;0x8b;0x04;0xb0;0x0f;0xa3;0xd0;0x73;0x41;
   0x4d;0x85;0xc0;0x74;0x40;0x48;0x83;0x7f;0x40;0x00;0x74;0x39;
   0x48;0xff;0x4f;0x40;0x48;0x89;0xf0;0x48;0xff;0xc8;0x48;0xc1;
   0xe0;0x04;0x4c;0x8b;0x0f;0x49;0x8b;0x04;0x01;0x49;0x89;0xc2;
   0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x73;0x1a;0x48;0xc1;
   0xe2;0x1f;0x48;0x39;0xd0;0x75;0x0a;0x48;0x89;0xce;0x31;0xd2;
   0xe9;0x94;0x00;0x00;0x00;0x48;0x89;0xf0;0xc3;0x31;0xc0;0xc3;
   0x53;0x41;0x54;0x41;0x55;0x41;0x56;0x41;0x57;0x49;0x89;0xd4;
   0x49;0x89;0xcd;0x49;0xff;0xc8;0x4d;0x89;0xc6;0x41;0x89;0xc7;
   0x41;0x81;0xe7;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x49;
   0x83;0xfa;0x03;0x74;0x1c;0x89;0xc6;0x81;0xe6;0xff;0xff;0xff;
   0x7f;0xe8;0x76;0xff;0xff;0xff;0x48;0x85;0xc0;0x74;0x48;0x48;
   0x89;0xc3;0x48;0x0f;0xba;0xeb;0x20;0xeb;0x06;0x48;0x89;0xc3;
   0x49;0xff;0xc5;0x4c;0x89;0xfe;0x4c;0x89;0xe2;0x4c;0x89;0xe9;
   0x4d;0x89;0xf0;0xe8;0x50;0xff;0xff;0xff;0x48;0x85;0xc0;0x74;
   0x22;0x4c;0x8b;0x47;0x20;0x41;0x8b;0x14;0x80;0x48;0x0f;0xba;
   0xe3;0x1f;0x72;0x06;0x89;0xd9;0x41;0x0b;0x14;0x88;0x48;0xc1;
   0xe3;0x1f;0x48;0x8d;0x34;0x03;0xe8;0x0a;0x00;0x00;0x00;0x41;
   0x5f;0x41;0x5e;0x41;0x5d;0x41;0x5c;0x5b;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_lintern_mc))));;

let HT_CLOSE_EXEC = X86_MK_EXEC_RULE ht_close_mc;;

let ht_close_frame = new_definition
 `ht_close_frame p =
    MAYCHANGE [RIP;RSP;RAX;RDX;RSI;R9;R10] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add p (word 64))]`;;

let ht_close_finish = new_definition
 `ht_close_finish stack ra a s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = a`;;

let ht_close_branch = new_definition
 `ht_close_branch pc stack ra p i v d (n:int64) fuel (mask:int32) k s <=>
    (if ~bit (val v MOD 32) mask then ht_close_finish stack ra i s
     else if n = word 0 \/ fuel = word 0 then ht_close_finish stack ra (word 0) s
     else read (memory :> bytes64 (word_add p (word 64))) s = word_sub fuel (word 1) /\
       (if 2 <= val(word_ushr k 62:int64) then
          read RIP s = word(pc+84) /\ read RSP s = stack /\ read RDX s = v /\
          read RAX s = k /\ read R10 s = word_ushr k 62
        else if k = word_shl v 31 then
          read RIP s = word(pc+225) /\ read RSP s = stack /\
          read RSI s = d /\ read RDX s = word 0
        else ht_close_finish stack ra i s))`;;

let ht_close_inspect_spec =
 `!pc stack ra p i v d n fuel mask k base masks.
    nonoverlapping (word_add p (word 64),8) (word pc,LENGTH ht_close_mc) /\
    nonoverlapping (word_add p (word 64),8) (stack,8) /\
    nonoverlapping (word_add p (word 64),8) (ht_key_addr base i,8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_close_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [p;i;v;d;n] s /\
          read (memory :> bytes64 p) s = base /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          read (memory :> bytes64 (word_add p (word 64))) s = fuel /\
          read (memory :> bytes32 (word_add masks (word(4 * val i)))) s = mask /\
          read (memory :> bytes64 (ht_key_addr base i)) s = k)
     (ht_close_branch pc stack ra p i v d n fuel mask k)
     (ht_close_frame p)`;;


let HT_CLOSE_INSPECT = prove
 (ht_close_inspect_spec,
  REWRITE_TAC[fst HT_CLOSE_EXEC;C_ARGUMENTS;ht_close_frame;SOME_FLAGS;
              ht_key_addr] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CLOSE_EXEC (1--4) THEN
  SUBGOAL_THEN `val(word_zx (v:int64):int32) MOD 32 = val v MOD 32`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;WORD_BLAST
       `word_zx (word_zx (w:int32):int64):int32 = w`])) THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_32] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `32 = 2 EXP 5`] THEN
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `bit (val(v:int64) MOD 32) (mask:int32)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_CLOSE_EXEC [5;6] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_close_branch;ht_close_finish]] THEN
  X86_STEPS_TAC HT_CLOSE_EXEC [5;6] THEN
  ASM_CASES_TAC `n:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_CLOSE_EXEC [7;8] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_close_branch;ht_close_finish]; ALL_TAC] THEN
  X86_STEPS_TAC HT_CLOSE_EXEC [7;8] THEN
  ASM_CASES_TAC `fuel:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_CLOSE_EXEC [9;10] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_close_branch;ht_close_finish]; ALL_TAC] THEN
  X86_STEPS_TAC HT_CLOSE_EXEC (9--18) THEN
  ASM_CASES_TAC `2 <= val(word_ushr (k:int64) 62)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_close_branch];ALL_TAC] THEN
  X86_STEPS_TAC HT_CLOSE_EXEC [19;20;21] THEN
  ASM_CASES_TAC `k:int64 = word_shl v 31` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;th]) THEN
    ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_CLOSE_EXEC [22;23;24];
    X86_STEPS_TAC HT_CLOSE_EXEC [22;23]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_close_branch;ht_close_finish]);;
