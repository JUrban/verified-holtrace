(* Compare the new operator against every live row. Unlike an
   application lookup, a different arity cannot excuse a duplicate. *)
needs "../outer-proof/tylookup.ml";;
needs "../../proof/manifest_fresh.ml";;

let ht_opfresh_mc = define_assert_from_elf "ht_opfresh_mc" "../opfresh.o"
  [0x48;0x85;0xc9;0x74;0x2d;0x48;0x39;0x72;0x08;0x75;0x1b;0x4c;
   0x8b;0x0a;0x49;0x89;0xf2;0x4d;0x85;0xd2;0x74;0x19;0x49;0xff;
   0xca;0x4e;0x0f;0xb6;0x1c;0x17;0x47;0x3a;0x1c;0x11;0x75;0x02;
   0xeb;0xeb;0x48;0x83;0xc2;0x20;0x48;0xff;0xc9;0xeb;0xd1;0x31;
   0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3];;

let HT_OPFRESH_EXEC = X86_MK_EXEC_RULE ht_opfresh_mc;;

let HT_OF_ZERO = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\
          read RIP s = word(pc+17) /\ read R10 s = word 0)
     (\s. read RIP s = word(pc+47))
     ht_tlu_bytes`,
  REWRITE_TAC[ht_tlu_bytes;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_OPFRESH_EXEC [1;2]);;

let HT_OF_CHAR = prove
 (`!pc a b x y n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\
          read RIP s = word(pc+17) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word(SUC n) /\
          read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x /\
          read (memory :> bytes8 (word_add b (word (1 * val (word n:int64))))) s = y)
     (\s. if x = y then read RIP s = word(pc+17) /\ read R10 s = word n
          else read RIP s = word(pc+38))
     ht_tlu_bytes`,
  ht_tlu_char_tac HT_OPFRESH_EXEC);;

let HT_OF_NAME = prove
 (`!n xs ys pc a b.
    LENGTH xs = n /\ LENGTH ys = n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\
          read RIP s = word(pc+17) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word n /\
          ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+38) /\ ~(xs = ys) \/ read RIP s = word(pc+47) /\ xs = ys)
     ht_tlu_inner`,
  ht_tlu_name_tac HT_OF_ZERO HT_OF_CHAR);;

let HT_OF_EMPTY = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RCX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_OPFRESH_EXEC (1--4));;

let HT_OF_FOUND = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word(pc+47) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_OPFRESH_EXEC [1;2]);;

let HT_OF_LATER = prove
 (`!pc p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word(pc+38) /\
          read RDX s = p /\ read RCX s = word(SUC n))
     (\s. read RIP s = word pc /\ read RCX s = word n /\ read RDX s = word_add p (word 32))
     ht_tlu_step`,
  REWRITE_TAC[ht_tlu_step;SOME_FLAGS;ADD1] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_OPFRESH_EXEC [1;2;3] THEN CONV_TAC WORD_RULE);;

let ht_of_head_tac exec =
  REWRITE_TAC[ht_tlu_head;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0) /\
    (val(word_sub (word l) (word m):int64) = 0 <=> l = m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec [1;2;3] THEN
  ASM_CASES_TAC `l:num = m` THEN FIRST_X_ASSUM (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC exec [4] THENL [X86_STEPS_TAC exec [5;6];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let HT_OF_HEAD = prove
 (`!pc p n m l b.
    SUC n < 2 EXP 64 /\ m < 2 EXP 64 /\ l < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word pc /\
          read RCX s = word(SUC n) /\ read RDX s = p /\ read RSI s = word m /\
          read (memory :> bytes64 p) s = b /\
          read (memory :> bytes64 (word_add p (word 8))) s = word l)
     (\s. read RIP s = word(pc+38) /\ ~(l = m) \/
          read RIP s = word(pc+17) /\ read R9 s = b /\ read R10 s = word m /\ l = m)
     ht_tlu_head`,
  ht_of_head_tac HT_OPFRESH_EXEC);;

let HT_OF_DISTINCT = prove
 (`!xs ys n m. ht_symbol (MAP val (xs:byte list)) = SOME n /\
    ht_symbol (MAP val (ys:byte list)) = SOME m /\ ~(xs = ys) ==> ~(n = m)`,
  REWRITE_TAC[HT_SYMBOL] THEN MESON_TAC[HT_MF_BYTES]);;

let ht_of_row_spec =
 `!prior pc p n name k r a xs key.
    SUC n < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ ht_symbol (MAP val xs) = SOME key ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word pc /\
          read RCX s = word(SUC n) /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read RDI s = a /\ ht_input s a xs /\ ht_op_row prior p (name,k,r) s)
     (\s. read RIP s = word(pc+38) /\ ~(key = name) \/ read RIP s = word(pc+47))
     ht_tlu_saved`;;

let HT_OF_ROW = prove
 (ht_of_row_spec,
  REWRITE_TAC[ensures;ht_op_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`n:num`;`LENGTH(xs:byte list)`;`LENGTH(bs:byte list)`;`b:int64`] HT_OF_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_tlu_saved_keep o MATCH_MP HT_TLU_HEAD_KEEP)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ht_tlu_pass THEN DISJ1_TAC THEN MATCH_MP_TAC HT_OF_DISTINCT THEN
    MAP_EVERY EXISTS_TAC [`xs:byte list`;`bs:byte list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`xs:byte list`;`bs:byte list`;`pc:num`;`a:int64`;`b:int64`]
        HT_OF_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  UNDISCH_THEN `LENGTH(bs:byte list) = LENGTH(xs:byte list)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[ht_tlu_saved;ht_tlu_base] THEN DISJ1_TAC THEN
  MATCH_MP_TAC HT_OF_DISTINCT THEN MAP_EVERY EXISTS_TAC [`xs:byte list`;`bs:byte list`] THEN ASM_REWRITE_TAC[]);;

let ht_opfresh_spec =
 `!ds prior pc p a xs key stack ra.
    LENGTH ds < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ ht_symbol (MAP val xs) = SOME key ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opfresh_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RCX s = word(LENGTH ds) /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read RDI s = a /\ ht_input s a xs /\ ht_op_store prior p ds s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ (read RAX s = word 0 \/ ~MEM key (MAP FST ds)))
     ht_tlu_base`;;

let HT_OPFRESH_MACHINE = prove
 (ht_opfresh_spec,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ensures;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OF_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_TLU_RET_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[MAP;MEM];ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`name:string`;`k:num`;`r:num`;`ds:(string#num#num)list`] THEN
  DISCH_THEN(LABEL_TAC "loop") THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ht_op_store] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`prior:num->type->bool`;`pc:num`;`p:int64`;`LENGTH(ds:(string#num#num)list)`;
     `name:string`;`k:num`;`r:num`;`a:int64`;`xs:byte list`;`key:string`] HT_OF_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_saved_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`LENGTH(ds:(string#num#num)list)`] HT_OF_LATER) THENL
     [ht_tlu_memory_tac;ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 ht_tlu_keep ASSUME_TAC o MATCH_MP HT_TLU_STEP_KEEP)) THEN
    REMOVE_THEN "loop" (MP_TAC o SPECL [`prior:num->type->bool`;`pc:num`;
      `word_add p (word 32):int64`;`a:int64`;`xs:byte list`;`key:string`;`stack:int64`;`ra:int64`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
     [ht_tlu_memory_tac THEN MATCH_MP_TAC HT_OP_STORE_STABLE THEN
      EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ht_tlu_keep) THEN
    ht_tlu_pass THEN ASM_REWRITE_TAC[MAP;FST;MEM];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OF_FOUND) THENL
   [ht_tlu_memory_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tlu_keep o MATCH_MP HT_TLU_RET_KEEP)) THEN
  ht_tlu_pass);;
