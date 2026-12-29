(* Type operators are kept in newest-first order. A successful lookup
   returns an ID for the canonical stamp, not the numerical ordinal. *)
needs "../../proof/byte_tail.ml";;
needs "../outer-proof/typaram.ml";;

let ht_tylookup_mc = define_assert_from_elf "ht_tylookup_mc" "../tylookup.o"
  [0x48;0x85;0xc9;0x74;0x35;0x48;0x39;0x72;0x08;0x75;0x21;0x4c;
   0x39;0x42;0x10;0x75;0x1b;0x4c;0x8b;0x0a;0x49;0x89;0xf2;0x4d;
   0x85;0xd2;0x74;0x19;0x49;0xff;0xca;0x4e;0x0f;0xb6;0x1c;0x17;
   0x47;0x3a;0x1c;0x11;0x75;0x02;0xeb;0xeb;0x48;0x83;0xc2;0x20;
   0x48;0xff;0xc9;0xeb;0xcb;0x48;0x8b;0x42;0x18;0xc3;0x31;0xc0;
   0xc3];;

let HT_TYLOOKUP_EXEC = X86_MK_EXEC_RULE ht_tylookup_mc;;

let ht_tlu_bytes = new_definition
 `ht_tlu_bytes =
    MAYCHANGE [RIP;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tlu_base = new_definition
 `ht_tlu_base s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read R8 t = read R8 s /\ read memory t = read memory s`;;

let ht_tlu_inner = new_definition
 `ht_tlu_inner s t <=>
    ht_tlu_base s t /\ read RSP t = read RSP s /\ read RCX t = read RCX s /\
    read RDX t = read RDX s /\ read R9 t = read R9 s`;;

let HT_TLU_BYTES = prove
 (`!s t. ht_tlu_bytes s t ==> ht_tlu_inner s t`,
  REWRITE_TAC[ht_tlu_bytes;ht_tlu_inner;ht_tlu_base] THEN HT_READ_FRAME_TAC);;

let HT_TLU_ZERO = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\
          read RIP s = word(pc+23) /\ read R10 s = word 0)
     (\s. read RIP s = word(pc+53))
     ht_tlu_bytes`,
  REWRITE_TAC[ht_tlu_bytes;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_TYLOOKUP_EXEC [1;2]);;

let ht_tlu_char_tac exec =
  REWRITE_TAC[ht_tlu_bytes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(word(SUC n):int64 = word 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC;VAL_WORD_0];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC exec [2;3] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `SUC n = n+1`;WORD_SUB_ADD]) THEN
  X86_STEPS_TAC exec [4;5] THEN RULE_ASSUM_TAC (REWRITE_RULE[HT_ON_BYTE]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `(x:byte) = y` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC exec [6] THENL
   [X86_STEPS_TAC exec [7];ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let HT_TLU_CHAR = prove
 (`!pc a b x y n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\
          read RIP s = word(pc+23) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word(SUC n) /\
          read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x /\
          read (memory :> bytes8 (word_add b (word (1 * val (word n:int64))))) s = y)
     (\s. if x = y then read RIP s = word(pc+23) /\ read R10 s = word n
          else read RIP s = word(pc+44))
     ht_tlu_bytes`,
  ht_tlu_char_tac HT_TYLOOKUP_EXEC);;

let ht_tlu_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_tlu_inner;ht_tlu_base];;

let ht_tlu_keep th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_tlu_inner;ht_tlu_base] th);;

let ht_tlu_name_tac zero charth =
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH_EQ_NIL] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPEC `pc:num` zero) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ht_tlu_keep o MATCH_MP HT_TLU_BYTES)) THEN ht_tlu_pass;ALL_TAC] THEN
  let split xs ts x =
    MP_TAC(ISPEC xs LIST_SNOC_EXISTS) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL;NOT_SUC];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN ts (X_CHOOSE_THEN x
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))) in
  split `xs:byte list` `us:byte list` `x:byte` THEN split `ys:byte list` `vs:byte list` `y:byte` THEN
  SUBGOAL_THEN `LENGTH(us:byte list) = n /\ LENGTH(vs:byte list) = n /\ n < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let look us a x =
    MP_TAC(SPECL [`n:num`;us;`s:x86state`;a;x] HT_ON_READ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] in
  look `us:byte list` `a:int64` `x:byte` THEN look `vs:byte list` `b:int64` `y:byte` THEN
  MP_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:byte`;`y:byte`;`n:num`] charth) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_tlu_keep o MATCH_MP HT_TLU_BYTES)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_tlu_pass THEN ASM_REWRITE_TAC[HT_MF_SNOC]] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`us:byte list`;`vs:byte list`;`pc:num`;`a:int64`;`b:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_tlu_pass THEN ASM_REWRITE_TAC[HT_MF_SNOC];;

let HT_TLU_NAME = prove
 (`!n xs ys pc a b.
    LENGTH xs = n /\ LENGTH ys = n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\
          read RIP s = word(pc+23) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word n /\
          ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+44) /\ ~(xs = ys) \/ read RIP s = word(pc+53) /\ xs = ys)
     ht_tlu_inner`,
  ht_tlu_name_tac HT_TLU_ZERO HT_TLU_CHAR);;

let ht_tlu_head = new_definition
 `ht_tlu_head = MAYCHANGE [RIP;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tlu_step = new_definition
 `ht_tlu_step = MAYCHANGE [RIP;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tlu_ret = new_definition
 `ht_tlu_ret = MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tlu_saved = new_definition
 `ht_tlu_saved s t <=>
    ht_tlu_base s t /\ read RSP t = read RSP s /\ read RCX t = read RCX s /\
    read RDX t = read RDX s`;;

let HT_TLU_HEAD_KEEP = prove
 (`!s t. ht_tlu_head s t ==> ht_tlu_saved s t`,
  REWRITE_TAC[ht_tlu_head;ht_tlu_saved;ht_tlu_base] THEN HT_READ_FRAME_TAC);;

let HT_TLU_STEP_KEEP = prove
 (`!s t. ht_tlu_step s t ==> ht_tlu_base s t /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_tlu_step;ht_tlu_base] THEN HT_READ_FRAME_TAC);;

let HT_TLU_RET_KEEP = prove
 (`!s t. ht_tlu_ret s t ==> ht_tlu_base s t`,
  REWRITE_TAC[ht_tlu_ret;ht_tlu_base] THEN HT_READ_FRAME_TAC);;

let HT_TLU_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RCX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TYLOOKUP_EXEC (1--4));;

let HT_TLU_FOUND = prove
 (`!pc stack ra p stamp. ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word(pc+53) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDX s = p /\
          read (memory :> bytes64 (word_add p (word 24))) s = stamp)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = stamp)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TYLOOKUP_EXEC [1;2]);;

let HT_TLU_LATER = prove
 (`!pc p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word(pc+44) /\
          read RDX s = p /\ read RCX s = word(SUC n))
     (\s. read RIP s = word pc /\ read RCX s = word n /\ read RDX s = word_add p (word 32))
     ht_tlu_step`,
  REWRITE_TAC[ht_tlu_step;SOME_FLAGS;ADD1] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_TYLOOKUP_EXEC [1;2;3] THEN CONV_TAC WORD_RULE);;

let HT_TLU_HEAD = prove
 (`!pc p n m l a r b.
    SUC n < 2 EXP 64 /\ m < 2 EXP 64 /\ l < 2 EXP 64 /\ a < 2 EXP 64 /\ r < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word pc /\
          read RCX s = word(SUC n) /\ read RDX s = p /\ read RSI s = word m /\ read R8 s = word a /\
          read (memory :> bytes64 p) s = b /\
          read (memory :> bytes64 (word_add p (word 8))) s = word l /\
          read (memory :> bytes64 (word_add p (word 16))) s = word r)
     (\s. read RIP s = word(pc+44) \/
          read RIP s = word(pc+23) /\ read R9 s = b /\ read R10 s = word m /\ l = m /\ r = a)
     ht_tlu_head`,
  REWRITE_TAC[ht_tlu_head;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0) /\
    (val(word_sub (word l) (word m):int64) = 0 <=> l = m) /\
    (val(word_sub (word r) (word a):int64) = 0 <=> r = a)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  let branch g i =
    ASM_CASES_TAC g THEN FIRST_X_ASSUM (fun th ->
      RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN X86_STEPS_TAC HT_TYLOOKUP_EXEC [i] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TYLOOKUP_EXEC [1;2;3] THEN
  branch `l:num = m` 4 THENL
   [X86_STEPS_TAC HT_TYLOOKUP_EXEC [5] THEN branch `r:num = a` 6 THENL
     [X86_STEPS_TAC HT_TYLOOKUP_EXEC [7;8];ALL_TAC];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_op_row = new_definition
 `ht_op_row prior p (name,k,r) s <=>
    ?b bs j. ht_symbol (MAP val bs) = SOME name /\ LENGTH bs < 2 EXP 64 /\
      r < 2 EXP 64 /\ j < 2 EXP 64 /\ prior j (ht_stamp k) /\
      read (memory :> bytes64 p) s = b /\
      read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH bs) /\
      read (memory :> bytes64 (word_add p (word 16))) s = word r /\
      read (memory :> bytes64 (word_add p (word 24))) s = word j /\ ht_input s b bs`;;

let ht_op_store = new_recursive_definition list_RECURSION
 `(ht_op_store prior p [] s <=> T) /\
  (ht_op_store prior p (CONS d ds) s <=>
    ht_op_row prior p d s /\ ht_op_store prior (word_add p (word 32)) ds s)`;;

let HT_OP_STORE_STABLE = prove
 (`!ds prior p s t.
    ht_op_store prior p ds s /\ read memory t = read memory s ==> ht_op_store prior p ds t`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_op_store;ht_op_row;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:int64`;`bs:byte list`;`j:num`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let ht_tlu_saved_keep th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_tlu_saved;ht_tlu_base] th);;

let ht_tlu_memory_tac =
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];;

let ht_tlu_row_spec =
 `!prior pc p n name k r a xs len.
    SUC n < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ len < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word pc /\
          read RCX s = word(SUC n) /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read R8 s = word len /\ read RDI s = a /\ ht_input s a xs /\
          ht_op_row prior p (name,k,r) s)
     (\s. read RIP s = word(pc+44) \/
          read RIP s = word(pc+53) /\ ht_symbol (MAP val xs) = SOME name /\ r = len /\
          prior (val(read (memory :> bytes64 (word_add p (word 24))) s)) (ht_stamp k))
     ht_tlu_saved`;;

let HT_TLU_ROW = prove
 (ht_tlu_row_spec,
  REWRITE_TAC[ensures;ht_op_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`n:num`;`LENGTH(xs:byte list)`;`LENGTH(bs:byte list)`;
     `len:num`;`r:num`;`b:int64`] HT_TLU_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_tlu_saved_keep o MATCH_MP HT_TLU_HEAD_KEEP)) THEN
  STRIP_TAC THENL [ht_tlu_pass;ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`xs:byte list`;`bs:byte list`;`pc:num`;`a:int64`;`b:int64`]
        HT_TLU_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  UNDISCH_THEN `LENGTH(bs:byte list) = LENGTH(xs:byte list)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[ht_tlu_saved;ht_tlu_base] THEN DISJ2_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_SIMP_TAC[READ_COMPONENT_COMPOSE;VAL_WORD;DIMINDEX_64;MOD_LT]);;

let ht_tlu_ok = new_definition
 `ht_tlu_ok prior ds xs len s <=>
    read RAX s = word 0 \/
    ?name k. ht_symbol (MAP val (xs:byte list)) = SOME name /\ MEM (name,k,len) ds /\
             prior (val(read RAX s)) (ht_stamp k)`;;

let HT_TLU_EXTEND = prove
 (`!prior d ds xs len s. ht_tlu_ok prior ds xs len s ==> ht_tlu_ok prior (CONS d ds) xs len s`,
  REWRITE_TAC[ht_tlu_ok;MEM] THEN MESON_TAC[]);;

let ht_tlu_loop_spec =
 `!ds prior pc p a xs len stack ra.
    LENGTH ds < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ len < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tylookup_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RCX s = word(LENGTH ds) /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read R8 s = word len /\ read RDI s = a /\ ht_input s a xs /\ ht_op_store prior p ds s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ ht_tlu_ok prior ds xs len s)
     ht_tlu_base`;;

let HT_TYLOOKUP_LOOP = prove
 (ht_tlu_loop_spec,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ensures;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_TLU_BAD) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_TLU_RET_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tlu_ok];ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`name:string`;`k:num`;`r:num`;`ds:(string#num#num)list`] THEN
  DISCH_THEN(LABEL_TAC "loop") THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ht_op_store] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`prior:num->type->bool`;`pc:num`;`p:int64`;`LENGTH(ds:(string#num#num)list)`;
     `name:string`;`k:num`;`r:num`;`a:int64`;`xs:byte list`;`len:num`] HT_TLU_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_saved_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`LENGTH(ds:(string#num#num)list)`] HT_TLU_LATER) THENL
     [ht_tlu_memory_tac;ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 ht_tlu_keep ASSUME_TAC o MATCH_MP HT_TLU_STEP_KEEP)) THEN
    REMOVE_THEN "loop" (MP_TAC o SPECL [`prior:num->type->bool`;`pc:num`;
      `word_add p (word 32):int64`;`a:int64`;`xs:byte list`;`len:num`;`stack:int64`;`ra:int64`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
     [ht_tlu_memory_tac THEN MATCH_MP_TAC HT_OP_STORE_STABLE THEN
      EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ht_tlu_keep) THEN
    ht_tlu_pass THEN MATCH_MP_TAC HT_TLU_EXTEND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;
    `read (memory :> bytes64 (word_add p (word 24))) t`] HT_TLU_FOUND) THENL
   [ht_tlu_memory_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tlu_keep o MATCH_MP HT_TLU_RET_KEEP)) THEN
  ht_tlu_pass THEN REWRITE_TAC[ht_tlu_ok] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`name:string`;`k:num`] THEN ASM_REWRITE_TAC[MEM;PAIR_EQ]);;

let HT_TLU_RESOLVE = prove
 (`!ds name k n args. ht_signature ds /\ MEM (name,k,n) (ht_operators ds) /\ LENGTH args = n ==>
    ~(name = "bool") /\ ~(name = "fun") /\
    ht_resolve_constructor (ht_operators ds) name args = SOME(ht_tyapp k args)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_operators;ht_resolve_constructor;MEM;PAIR_EQ;FST;SND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `h:ht_entry` (cases "ht_entry")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ht_signature;ht_operators;ht_tyops;APPEND;MEM;PAIR_EQ] THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_can_declare;ht_operator_fresh;ht_resolve_constructor;FST;SND;MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[FST];ASM_MESON_TAC[]]);;

let HT_TLU_FULL_TYPE = prove
 (`!ds tys payload n args params xs prior s.
    ht_signature ds /\ ht_read_mag payload = SOME(n,args) /\ n <= LENGTH args /\
    ht_read_parameters tys n args = SOME(params,MAP val xs) /\ LENGTH params = n /\
    ht_tlu_ok prior (ht_operators ds) xs n s /\ ~(read RAX s = word 0) ==>
    ?k. prior (val(read RAX s)) (ht_stamp k) /\
        ht_full_type ds tys (CONS 98 payload) = SOME(ht_tyapp k params)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tlu_ok] THEN STRIP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`name:string`;`k:num`;`n:num`;`params:type list`] HT_TLU_RESOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[ht_full_type;NOT_CONS_NIL;HD;TL;ht_bind;FST;SND;ARITH_RULE `~(98 = 97)`]);;
