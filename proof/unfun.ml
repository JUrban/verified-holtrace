(* A function type has two valid component IDs. *)
needs "../../proof/typegraph.ml";;
needs "../../proof/emit.ml";;

let ht_unfun_mc = define_assert_from_elf "ht_unfun_mc" "../unfun.o"
 ([0x48;0x8d;0x44;0x36;0xfe;0x48;0x8b;0x04;0xc7;0x48;0x89;0xc1;
   0x48;0xc1;0xe9;0x3e;0x48;0x83;0xf9;0x02;0x75;0x15;0x48;0x89;
   0xc1;0x48;0x81;0xe1;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;
   0x48;0x25;0xff;0xff;0xff;0x7f;0xc3;0x31;0xc0;0xc3]);;

let HT_UNFUN_EXEC = X86_MK_EXEC_RULE ht_unfun_mc;;

let HT_PACK_FIELDS = prove
 (`!tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    word_ushr (ht_pack tag a b) 62 = word tag /\
    word_and (word_ushr (ht_pack tag a b) 31) (word 2147483647) = word a /\
    word_and (ht_pack tag a b) (word 2147483647) = word b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word tag:int64) = tag` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2147483647 = 2 EXP 31 - 1`;WORD_AND_MASK_WORD] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ];AP_TERM_TAC;AP_TERM_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_USHR;HT_PACK_VAL] THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a*2 EXP 31 + b` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `tag:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b:num` THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `tag*2 EXP 31 + a` THEN ASM_ARITH_TAC]);;

let HT_UNFUN_SUBROUTINE = prove
 (`!base i tag a b pc stack ra.
    i < 2 EXP 60 /\ tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_unfun_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(SUC i)] s /\
           read (memory :> bytes64 (word_add base (word(16*i)))) s = ht_pack tag a b)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if tag = 2 then read RAX s = word a /\ read RCX s = word b
            else read RAX s = word 0))
      (MAYCHANGE [RIP;RSP;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_UNFUN_EXEC [1] THEN
  FIRST_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_PAIR_OFFSET th])) THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC (MATCH_MP HT_PAIR_OFFSET th)) THEN
  X86_STEPS_TAC HT_UNFUN_EXEC [2;3;4;5] THEN
  SUBGOAL_THEN `val(word_sub (word_ushr (ht_pack tag a b) 62) (word 2)) = 0 <=> tag = 2`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `tag < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;HT_PACK_FIELDS;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `tag = 2` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_UNFUN_EXEC (6--11);X86_STEPS_TAC HT_UNFUN_EXEC (6--8)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_PACK_FIELDS;ARITH]);;

let ht_unfun_result = new_definition
 `ht_unfun_result types ft s <=>
    (read RAX s = word 0 /\ ~(?x y. ft = Fun x y)) \/
    (?a b x y. ft = Fun x y /\ types a x /\ types b y /\
       0 < a /\ a < 2 EXP 31 /\ 0 < b /\ b < 2 EXP 31 /\
       read RAX s = word a /\ read RCX s = word b)`;;

let HT_UNFUN_RESULT = prove
 (`!names types ks ft tag a b s.
    ht_graph (ht_tykey names) types ks /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    ht_tyshape names types ft tag a b /\
    (if tag = 2 then read RAX s = word a /\ read RCX s = word b
     else read RAX s = word 0)
    ==> ht_unfun_result types ft s`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `ft:type` (cases "type")) THEN
  REWRITE_TAC[ht_tyshape;ht_unfun_result;type_DISTINCT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  FIRST_X_ASSUM (fun th -> if lhs(concl th) = `tag:num` then SUBST_ALL_TAC th else failwith "tag") THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_EQ]) THEN ASM_MESON_TAC[HT_GRAPH_BOUND]);;

let HT_UNFUN = prove
 (`!names types ks f ft base pc stack ra.
    ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\ types f ft
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_unfun_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word f] s /\ ht_storage ht_hash ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_unfun_result types ft s)
      (MAYCHANGE [RIP;RSP;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < f /\ f <= LENGTH (ks:int64 list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN
  MP_TAC(SPEC `f:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `i < 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
        `SUC i`;`ft:type`;`ht_hash:int64->num`;`base:int64`;`s:x86state`] HT_TYPE_READ) THEN
  ASM_REWRITE_TAC[SUC_SUB1;ht_tykey] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`base:int64`;`i:num`;`tag:num`;`a:num`;`b:num`;
      `pc:num`;`stack:int64`;`ra:int64`] HT_UNFUN_SUBROUTINE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC HT_UNFUN_RESULT THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ks:int64 list`;`tag:num`;`a:num`;`b:num`] THEN
  ASM_REWRITE_TAC[]);;
