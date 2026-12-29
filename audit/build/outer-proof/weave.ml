(* Read-only union and deletion on the archived intervals. The claim chooses the next key. *)
needs "../outer-proof/merge_set.ml";;
needs "../outer-proof/cached_validator.ml";;

let ht_weave_mc = define_assert_from_elf "ht_weave_mc" "../weave.o"
 ([0x66;0x49;0x0f;0x7e;0xc6;0x48;0xc7;0xc0;0xff;0xff;0xff;0xff;
   0x48;0x39;0xf9;0x74;0x11;0x48;0x8b;0x07;0x41;0x8b;0x44;0xc2;
   0x04;0x41;0x8b;0x04;0x83;0x4c;0x39;0xf0;0x74;0x4d;0x48;0xc7;
   0xc5;0xff;0xff;0xff;0xff;0x49;0x39;0xf0;0x74;0x11;0x48;0x8b;
   0x2e;0x41;0x8b;0x6c;0xea;0x04;0x41;0x8b;0x2c;0xab;0x4c;0x39;
   0xfd;0x74;0x23;0x49;0x39;0xd1;0x74;0x31;0x4c;0x8b;0x32;0x47;
   0x8b;0x74;0xf2;0x04;0x47;0x8b;0x34;0xb3;0x48;0x83;0xc2;0x08;
   0x4c;0x39;0xf0;0x75;0x0f;0x48;0x83;0xc7;0x08;0x4c;0x39;0xf5;
   0x75;0x9e;0x48;0x83;0xc6;0x08;0xeb;0x98;0x4c;0x39;0xf5;0x74;
   0xf5;0xeb;0x16;0x48;0x83;0xc7;0x08;0xeb;0x8b;0x48;0x39;0xf9;
   0x75;0x0b;0x49;0x39;0xf0;0x75;0x06;0xb8;0x01;0x00;0x00;0x00;
   0xc3;0x31;0xc0;0xc3]);;

let HT_WEAVE_EXEC = X86_MK_EXEC_RULE ht_weave_mc;;

let ht_weave_frame = new_definition
 `ht_weave_frame =
    MAYCHANGE [RIP;RAX;RBP;R14;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_weave_at = new_definition
 `ht_weave_at pc l r q s <=>
    read RIP s = word pc /\ read RDI s = l /\ read RSI s = r /\ read RDX s = q`;;

let ht_weave_word = new_definition
 `ht_weave_word slots cache p m =
   word_zx (read (bytes32 (word_add cache (word (4 * val
     (read (bytes32 (word_add (word_add slots (word(8 * val(read (bytes64 p) m)))) (word 4))) m))))) m):int64`;;

let ht_weave_left_spec =
 `!pc l le r q slots cache x i n a vec.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at pc l r q s /\
          read RCX s = le /\ read R10 s = slots /\ read R11 s = cache /\
          read YMM0 s = vec /\ word_zx (word_subword vec (0,128):int128) = (x:int64) /\
          read (memory :> bytes64 l) s = i /\
          read (memory :> bytes32 (word_add slots (word(8*val i+4)))) s = n /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx n:int64))))) s = a)
     (\s. if ~(l = le) /\ word_zx (a:int32) = x
          then ht_weave_at pc (word_add l (word 8)) r q s
          else ht_weave_at (pc+34) l r q s /\
               read RAX s = if l = le then word_neg (word 1) else word_zx a)
     ht_weave_frame`;;


let HT_WEAVE_LEFT = prove
 (ht_weave_left_spec,
  REWRITE_TAC[ht_weave_frame;ht_weave_at;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `le:int64 = l` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [4] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  X86_STEPS_TAC HT_WEAVE_EXEC (5--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `word_zx (a:int32) = (x:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [9] THENL
   [X86_STEPS_TAC HT_WEAVE_EXEC [10;11];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_weave_right_spec =
 `!pc l r re q slots cache y i n b a.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at (pc+34) l r q s /\
          read R8 s = re /\ read R10 s = slots /\ read R11 s = cache /\
          read R15 s = y /\ read RAX s = a /\
          read (memory :> bytes64 r) s = i /\
          read (memory :> bytes32 (word_add slots (word(8*val i+4)))) s = n /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx n:int64))))) s = b)
     (\s. if ~(r = re) /\ word_zx (b:int32) = y
          then ht_weave_at pc l (word_add r (word 8)) q s
          else ht_weave_at (pc+63) l r q s /\ read RAX s = a /\
               read RBP s = if r = re then word_neg (word 1) else word_zx b)
     ht_weave_frame`;;

let HT_WEAVE_RIGHT = prove
 (ht_weave_right_spec,
  REWRITE_TAC[ht_weave_frame;ht_weave_at;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `re:int64 = r` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [3] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  X86_STEPS_TAC HT_WEAVE_EXEC (4--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `word_zx (b:int32) = (y:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [8] THENL
   [X86_STEPS_TAC HT_WEAVE_EXEC [9;10];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_weave_claim_spec =
 `!pc l le r re q qe slots cache i n c a b.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at (pc+63) l r q s /\
          read RCX s = le /\ read R8 s = re /\ read R9 s = qe /\
          read R10 s = slots /\ read R11 s = cache /\
          read RAX s = a /\ read RBP s = b /\
          read (memory :> bytes64 q) s = i /\
          read (memory :> bytes32 (word_add slots (word(8*val i+4)))) s = n /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx n:int64))))) s = c)
     (\s. if q = qe then read RIP s = (if l = le /\ r = re then word(pc+127) else word(pc+133))
          else if a = word_zx (c:int32) \/ b = word_zx c then
            ht_weave_at pc (if a = word_zx c then word_add l (word 8) else l)
                           (if b = word_zx c then word_add r (word 8) else r)
                           (word_add q (word 8)) s
          else read RIP s = word(pc+133))
     ht_weave_frame`;;

let ht_weave_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [n];;

let HT_WEAVE_CLAIM = prove
 (ht_weave_claim_spec,
  REWRITE_TAC[ht_weave_frame;ht_weave_at;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [1] THEN
  ht_weave_branch `qe:int64 = q` 2 THENL
   [X86_STEPS_TAC HT_WEAVE_EXEC [3] THEN ht_weave_branch `le:int64 = l` 4 THENL
     [X86_STEPS_TAC HT_WEAVE_EXEC [5] THEN ht_weave_branch `re:int64 = r` 6;ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_WEAVE_EXEC (3--7) THEN
  ht_weave_branch `a:int64 = word_zx (c:int32)` 8 THENL
   [X86_STEPS_TAC HT_WEAVE_EXEC [9;10] THEN ht_weave_branch `b:int64 = word_zx (c:int32)` 11 THENL
     [X86_STEPS_TAC HT_WEAVE_EXEC [12;13];ALL_TAC];
    X86_STEPS_TAC HT_WEAVE_EXEC [9] THEN ht_weave_branch `b:int64 = word_zx (c:int32)` 10 THENL
     [X86_STEPS_TAC HT_WEAVE_EXEC [11;12];X86_STEPS_TAC HT_WEAVE_EXEC [11]]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
