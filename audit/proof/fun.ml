(* A function type has two references followed by exactly three keyword bytes. *)
needs "../../proof/token.ml";;
needs "../../proof/args.ml";;
needs "../../proof/typegraph.ml";;

let ht_fun_mc = define_assert_from_elf "ht_fun_mc" "../fun.o"
 ([0x4c;0x8d;0x14;0x37;0x41;0x52;0xe8;0x62;0x00;0x00;0x00;0x5f;
   0x48;0x83;0xfa;0x03;0x75;0x2e;0x48;0xc1;0xe0;0x1f;0x48;0x01;
   0xc8;0x49;0xb8;0x00;0x00;0x00;0x00;0x00;0x00;0x00;0x80;0x49;
   0x01;0xc0;0x48;0x83;0xef;0x03;0xbe;0x03;0x00;0x00;0x00;0xe8;
   0x14;0x00;0x00;0x00;0x48;0x3d;0x6e;0x75;0x66;0x01;0x75;0x04;
   0x4c;0x89;0xc0;0xc3;0x48;0xc7;0xc0;0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_token_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_pair_mc))));;

let HT_FUN_EXEC = X86_MK_EXEC_RULE ht_fun_mc;;

let HT_PAIR_TRAIL = prove
 (`!n bs i j ys. ht_read_pair n (MAP val (bs:byte list)) = SOME(i,j,ys)
    ==> ?ds zs. bs = APPEND ds zs /\ ys = MAP val zs`,
  REWRITE_TAC[HT_READ_PAIR;ht_indices] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (X_CHOOSE_TAC `ds:num list` o MATCH_MP HT_INDEX_TRAIL) THEN
  FIRST_X_ASSUM (X_CHOOSE_TAC `es:num list` o MATCH_MP HT_INDEX_TRAIL) THEN
  ASM_MESON_TAC[APPEND_ASSOC;HT_MAP_TRAIL]);;

let HT_TOKEN_TEXT = prove
 (`!xs ys. LENGTH(ys:byte list) <= 7 ==>
    (ht_token_word xs = ht_token_word ys <=> MAP val xs = MAP val ys)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_TOKEN_MATCH] THEN
  EQ_TAC THENL [SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `val:byte->num` INJECTIVE_MAP) THEN
  REWRITE_TAC[VAL_EQ] THEN MESON_TAC[]);;

let ht_keyword l =
  let term = mk_list(map (fun n -> mk_comb(`word:num->byte`,mk_small_numeral n)) l,`:byte`) in
  let th = SPECL [`zs:byte list`;term] HT_TOKEN_TEXT in
  let t = REWRITE_CONV[ht_token_word;ht_token_acc;LENGTH;VAL_WORD;DIMINDEX_8] THENC
          NUM_REDUCE_CONV in
  let eq = t (mk_comb(`ht_token_word`,term)) in
  CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[eq;LENGTH;MAP;VAL_WORD;DIMINDEX_8] th);;

let HT_FUN_TEXT = ht_keyword [102;117;110];;

let ht_fun_key = new_definition
 `ht_fun_key xs ys =
     ht_bind (ht_read_pair (LENGTH xs) ys)
       (\p. if SND(SND p) = ht_text "fun"
            then SOME(ht_pack 2 (val (EL (FST p) (xs:int64 list)))
                                (val (EL (FST(SND p)) xs)))
            else NONE)`;;

let ht_key_word = new_recursive_definition option_RECURSION
 `(ht_key_word NONE:int64 = word 18446744073709551615) /\
  (ht_key_word (SOME k) = k)`;;

let ht_fun_spec =
 `!bs a tbl tys base pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 72),72))
      [(word pc,LENGTH ht_fun_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH tys)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fun_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);base] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base tys s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = ht_key_word(ht_fun_key tys (MAP val bs)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_sub stack (word 72))])`;;

let HT_FUN_SUBROUTINE = prove
 (ht_fun_spec,
  REWRITE_TAC[ALL;fst HT_FUN_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FUN_EXEC [1;2;3] THEN HT_ARGS_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fun_mc,HT_FUN_EXEC,109,ht_pair_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_PAIR_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`base:int64`;
    `pc + 109`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THEN
  HT_ARGS_STACK_TAC THEN
  UNDISCH_TAC `ht_pair_result tys (ht_read_pair (LENGTH tys) (MAP val (bs:byte list))) s4` THEN
  REWRITE_TAC[ht_fun_key] THEN
  ASM_CASES_TAC `ht_read_pair (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = NONE` THENL
   [ASM_REWRITE_TAC[ht_pair_result;ht_bind;ht_key_word] THEN DISCH_TAC THEN
    X86_STEPS_TAC HT_FUN_EXEC [5] THEN HT_ARGS_STACK_TAC THEN
    X86_STEPS_TAC HT_FUN_EXEC [6;7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `?p q us. ht_read_pair (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = SOME(p,q,us)`
   (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
     (X_CHOOSE_THEN `us:num list` ASSUME_TAC))) THENL
   [UNDISCH_TAC `~(ht_read_pair (LENGTH(tys:int64 list)) (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_pair (LENGTH(tys:int64 list)) (MAP val (bs:byte list))`,
              `p:(num#num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LENGTH_MAP] o
               MATCH_MP HT_INDICES o REWRITE_RULE[HT_READ_PAIR]) THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_PAIR_TRAIL) THEN
  ASM_REWRITE_TAC[ht_pair_result;ht_bind;LENGTH_MAP] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_FUN_EXEC [5] THEN HT_ARGS_STACK_TAC THEN
  X86_STEPS_TAC HT_FUN_EXEC [6] THEN
  SUBGOAL_THEN
   `val(word_sub (word(LENGTH(zs:byte list))) (word 3):int64) = 0 <=> LENGTH zs = 3`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `LENGTH(zs:byte list) = 3` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(MAP val (zs:byte list) = [102;117;110])` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
      REWRITE_TAC[LENGTH_MAP;LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_FUN_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_key_word]] THEN
  X86_STEPS_TAC HT_FUN_EXEC (7--14) THEN HT_ARGS_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word 3):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s14 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s14 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fun_mc,HT_FUN_EXEC,72,ht_token_mc,REWRITE_RULE[ht_input] HT_TOKEN_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`pc + 72`;
    `word_sub stack (word 8):int64`;`word(pc+52):int64`] 15 THENL
   [UNDISCH_TAC `read (memory :> bytelist(word_add a (word(LENGTH (ds:byte list))),LENGTH (zs:byte list))) s14 = zs` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_ARGS_STACK_TAC THEN
  X86_STEPS_TAC HT_FUN_EXEC [16] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_FUN_TEXT]) THEN
  ASM_CASES_TAC `MAP val (zs:byte list) = [102;117;110]` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_FUN_EXEC [17;18;19] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_key_word;ht_pack] THEN CONV_TAC WORD_RULE);;
