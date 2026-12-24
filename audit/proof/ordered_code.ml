(* The compare loop is unsigned. The end of the right-hand string
   rejects even when the left-hand string also ends. *)
needs "../outer-proof/aintro.ml";;

let ht_ordered_mc = define_assert_from_elf "ht_ordered_mc" "../ordered.o"
  [0x48;0x83;0xfe;0x02;0x72;0x3d;0x48;0x8b;0x17;0x48;0x8b;0x4f;
   0x08;0x4c;0x8b;0x47;0x10;0x4c;0x8b;0x4f;0x18;0x4d;0x85;0xc9;
   0x74;0x26;0x48;0x85;0xc9;0x74;0x18;0x0f;0xb6;0x02;0x41;0x3a;
   0x00;0x72;0x10;0x77;0x17;0x48;0xff;0xc2;0x49;0xff;0xc0;0x48;
   0xff;0xc9;0x49;0xff;0xc9;0xeb;0xde;0x48;0x83;0xc7;0x10;0x48;
   0xff;0xce;0xeb;0xc0;0x31;0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;
   0xc3];;

let HT_ORDERED_EXEC = X86_MK_EXEC_RULE ht_ordered_mc;;

let ht_ord_octet = new_definition
 `ht_ord_octet = MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_ord_saved = new_definition
 `ht_ord_saved s t <=>
    read RSP t = read RSP s /\ read memory t = read memory s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s /\ ht_chn_regs s t`;;

let HT_ORD_OCTET_KEEP = prove
 (`!s t. ht_ord_octet s t ==> ht_ord_saved s t`,
  REWRITE_TAC[ht_ord_octet;ht_ord_saved;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let HT_ORD_ZERO = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word(pc+21) /\ read R9 s = word 0)
     (\s. read RIP s = word(pc+64)) ht_ord_octet`,
  REWRITE_TAC[ht_ord_octet;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_ORDERED_EXEC [1;2]);;

let HT_ORD_PREFIX = prove
 (`!pc m. SUC m < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word(pc+21) /\
          read R9 s = word(SUC m) /\ read RCX s = word 0)
     (\s. read RIP s = word(pc+55)) ht_ord_octet`,
  REWRITE_TAC[ht_ord_octet;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(word(SUC m):int64 = word 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC;VAL_WORD_0];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ORDERED_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC m):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_ORDERED_EXEC (2--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ord_octet_spec =
 `!pc a b x y n m. SUC n < 2 EXP 64 /\ SUC m < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word(pc+21) /\
          read RDX s = a /\ read RCX s = word(SUC n) /\ read R8 s = b /\ read R9 s = word(SUC m) /\
          read (memory :> bytes8 a) s = x /\ read (memory :> bytes8 b) s = y)
     (\s. if val x < val y then read RIP s = word(pc+55)
          else if x = y then
             read RIP s = word(pc+21) /\ read RDX s = word_add a (word 1) /\
             read RCX s = word n /\ read R8 s = word_add b (word 1) /\ read R9 s = word m
          else read RIP s = word(pc+64)) ht_ord_octet`;;

let ht_ord_branch test n =
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ORDERED_EXEC [n];;

let HT_ORD_ZX = WORD_BLAST `!x:byte. word_zx (word_zx x:int32):int64 = word_zx x`;;

let HT_ORD_CF = prove
 (`!a b:byte. ~(&(val a) - &(val b):int = &(val (word_sub a b))) <=> val a < val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `val(b:byte) <= val(a:byte)` THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_CASES;INT_OF_NUM_SUB];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    MP_TAC(SPEC `val (word_sub a b:byte)` INT_POS) THEN INT_ARITH_TAC]);;

let HT_ORD_OCTET = prove
 (ht_ord_octet_spec,
  REWRITE_TAC[ht_ord_octet;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word(SUC n):int64 = word 0) /\ ~(word(SUC m):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC;VAL_WORD_0];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ORDERED_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC m):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_ORDERED_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_ORDERED_EXEC (4--6) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_ORD_ZX;HT_ON_BYTE;HT_ORD_CF;VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ht_ord_branch `val(x:byte) < val(y:byte)` 7 THENL
   [ALL_TAC;ht_ord_branch `(x:byte) = y` 8 THENL
     [X86_STEPS_TAC HT_ORDERED_EXEC (9--13);ALL_TAC]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let ht_ord_cmp_spec =
 `!xs ys pc a b. LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word(pc+21) /\
          read RDX s = a /\ read RCX s = word(LENGTH xs) /\
          read R8 s = b /\ read R9 s = word(LENGTH ys) /\ ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc + (if ht_earlier (MAP val xs) (MAP val ys) then 55 else 64)))
     ht_ord_saved`;;

let ht_ord_keep th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_ord_saved;ht_chn_regs] th);;

let ht_ord_done =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ord_saved;ht_chn_regs;MAP;ht_earlier;NOT_CONS_NIL;HD;TL;VAL_EQ];;

let HT_ORD_CMP = prove
 (ht_ord_cmp_spec,
  LIST_INDUCT_TAC THENL [ALL_TAC;FIRST_X_ASSUM (LABEL_TAC "prev")] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ys:byte list` list_CASES) THEN
  REWRITE_TAC[ensures;LENGTH;HT_INPUT_CONS] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_ORD_ZERO);
    MP_TAC(SPECL [`pc:num`;`LENGTH(t:byte list)`] HT_ORD_PREFIX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC];
    HT_CHAIN_TAC(SPEC `pc:num` HT_ORD_ZERO);
    MP_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`h:byte`;`h':byte`;
      `LENGTH(t:byte list)`;`LENGTH(t':byte list)`] HT_ORD_OCTET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC]] THEN
  (CONJ_TAC ORELSE ALL_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_ord_keep o MATCH_MP HT_ORD_OCTET_KEEP)) THEN
  TRY (DISCH_TAC THEN ht_ord_done THEN NO_TAC) THEN
  COND_CASES_TAC THENL [DISCH_TAC THEN ht_ord_done;ALL_TAC] THEN
  COND_CASES_TAC THENL [STRIP_TAC;DISCH_TAC THEN ht_ord_done] THEN
  REMOVE_THEN "prev" (MP_TAC o SPECL [`t':byte list`;`pc:num`;`word_add a (word 1):int64`;
    `word_add b (word 1):int64`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_input;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_input;bytes_loaded;READ_COMPONENT_COMPOSE];
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_ord_keep) THEN
    ht_ord_done THEN REWRITE_TAC[LT_REFL]]);;

let HT_ORD_HEAD = prove
 (`!pc buf a b n m k. SUC(SUC k) < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\
          read RDI s = buf /\ read RSI s = word(SUC(SUC k)) /\
          read (memory :> bytes64 buf) s = a /\
          read (memory :> bytes64 (word_add buf (word 8))) s = word n /\
          read (memory :> bytes64 (word_add buf (word 16))) s = b /\
          read (memory :> bytes64 (word_add buf (word 24))) s = word m)
     (\s. read RIP s = word(pc+21) /\ read RDX s = a /\ read RCX s = word n /\
          read R8 s = b /\ read R9 s = word m) ht_ord_octet`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ord_octet;SOME_FLAGS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC(SUC k)):int64) < 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ORDERED_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(val(word(SUC(SUC k)):int64) < 2)`]) THEN
  X86_STEPS_TAC HT_ORDERED_EXEC (2--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ord_move = new_definition
 `ht_ord_move = MAYCHANGE [RIP;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_ord_frame = new_definition
 `ht_ord_frame s t <=>
    read memory t = read memory s /\ read RSP t = read RSP s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s /\ ht_chn_regs s t`;;

let HT_ORD_MOVE_KEEP = prove
 (`!s t. ht_ord_move s t ==> ht_ord_frame s t`,
  REWRITE_TAC[ht_ord_frame;ht_ord_move;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let HT_ORD_ADVANCE = prove
 (`!pc buf k. ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word(pc+55) /\
          read RDI s = buf /\ read RSI s = word(SUC k))
     (\s. read RIP s = word pc /\ read RDI s = word_add buf (word 16) /\ read RSI s = word k)
     ht_ord_move`,
  REWRITE_TAC[ht_ord_move;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_ORDERED_EXEC (1--3) THEN CONV_TAC WORD_RULE);;

let HT_ORD_SHORT = prove
 (`!pc n. n < 2 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\ read RSI s = word n)
     (\s. read RIP s = word(pc+67)) ht_ord_octet`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ord_octet;SOME_FLAGS;ARITH_RULE `n < 2 <=> n = 0 \/ n = 1`] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN X86_SIM_TAC HT_ORDERED_EXEC [1;2]);;

let ht_ord_exit = new_definition
 `ht_ord_exit s t <=>
    read memory t = read memory s /\ read R10 t = read R10 s /\
    read R11 t = read R11 s /\ ht_chn_regs s t`;;

let ht_ord_return = new_definition
 `ht_ord_return = MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_ORD_RETURN_KEEP = prove
 (`!s t. ht_ord_return s t ==> ht_ord_exit s t`,
  REWRITE_TAC[ht_ord_return;ht_ord_exit;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let HT_ORD_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RIP s = word(pc + (if ok then 67 else 64)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_ord_return`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ord_return;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ORDERED_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
