(* The second fetch receives just the suffix left by the first. *)
needs "../../proof/fetch.ml";;
needs "../../proof/terms.ml";;

let ht_pair_mc = define_assert_from_elf "ht_pair_mc" "../pair.o"
 ([0x41;0x50;0x51;0x52;0x48;0x8d;0x04;0x37;0x50;0xe8;0x20;0x00;
   0x00;0x00;0x5f;0x48;0x89;0xd6;0x5a;0x59;0x41;0x58;0x48;0x83;
   0xfe;0xff;0x74;0x0e;0x48;0x29;0xf7;0x50;0xe8;0x09;0x00;0x00;
   0x00;0x48;0x89;0xc1;0x58;0xc3;0x48;0x89;0xf2;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fetch_mc))));;

let HT_PAIR_EXEC = X86_MK_EXEC_RULE ht_pair_mc;;

let HT_MAG_TRAIL = prove
 (`!xs m ys. ht_magnitude xs m ys ==> ?ds. xs = APPEND ds ys`,
  REWRITE_TAC[ht_magnitude] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xs:num list`;`0`] HT_SCAN_SUFFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ds:num list` STRIP_ASSUME_TAC) THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `APPEND ds [HD (zs:num list)]` THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN
    AP_TERM_TAC THEN MP_TAC(ISPEC `zs:num list` CONS_HD_TL) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let HT_INDEX_TRAIL = prove
 (`!n xs i ys. ht_index n xs i ys ==> ?ds. xs = APPEND ds ys`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_index;TL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `[h:num]` THEN ASM_REWRITE_TAC[APPEND];
    FIRST_ASSUM (X_CHOOSE_THEN `ds:num list` ASSUME_TAC o MATCH_MP HT_MAG_TRAIL) THEN
    EXISTS_TAC `CONS (h:num) ds` THEN ASM_REWRITE_TAC[APPEND];
    ASM_MESON_TAC[HT_MAG_TRAIL]]);;

let HT_MAP_TRAIL = prove
 (`!ds ys bs. MAP val (bs:byte list) = APPEND ds ys ==>
    ?rs zs. bs = APPEND rs zs /\ ys = MAP val zs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`;`bs:byte list`] THEN ASM_REWRITE_TAC[APPEND];
    GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    REWRITE_TAC[MAP;APPEND;NOT_CONS_NIL;CONS_11] THEN
    MAP_EVERY X_GEN_TAC [ `b:byte`;`bs:byte list`] THEN DISCH_THEN(K ALL_TAC) THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`ys:num list`;`bs:byte list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`CONS (b:byte) rs`;`zs:byte list`] THEN ASM_REWRITE_TAC[APPEND]]);;

let HT_READ_TRAIL = prove
 (`!n bs i ys. ht_read_index n (MAP val (bs:byte list)) = SOME(i,ys)
    ==> ?ds zs. bs = APPEND ds zs /\ ys = MAP val zs`,
  REWRITE_TAC[HT_READ_INDEX] THEN MESON_TAC[HT_INDEX_TRAIL;HT_MAP_TRAIL]);;

let ht_pair_result = new_recursive_definition option_RECURSION
 `(ht_pair_result xs NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_pair_result xs (SOME (p:num#num#num list)) s <=>
     read RAX s = EL (FST p) xs /\ read RCX s = EL (FST(SND p)) xs /\
     read RDX s = word(LENGTH(SND(SND p))))`;;

let HT_PAIR_STACK_TAC =
  RULE_ASSUM_TAC (REWRITE_RULE
    [WORD_RULE `word_sub (word_sub s (word n)) (word m):int64 = word_sub s (word(n+m))`;
     ARITH_RULE `8+8=16`; ARITH_RULE `8+16=24`; ARITH_RULE `8+24=32`;
     ARITH_RULE `8+32=40`; ARITH_RULE `16+8=24`; ARITH_RULE `16+16=32`;
     ARITH_RULE `40+8=48`; ARITH_RULE `40+16=56`;
     WORD_RULE `word_add (word_sub s (word 40)) (word 8):int64 = word_sub s (word 32)`;
     WORD_RULE `word_add (word_sub s (word 32)) (word 8):int64 = word_sub s (word 24)`;
     WORD_RULE `word_add (word_sub s (word 24)) (word 8):int64 = word_sub s (word 16)`;
     WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
     WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`;
     MULT_CLAUSES;WORD_VAL]);;

let HT_PAIR_POP_TAC =
  HT_PAIR_STACK_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_PAIR_EXEC [i] THEN HT_PAIR_STACK_TAC) (8--14));;

let HT_PAIR_SUBROUTINE = prove
 (`!bs a tbl xs base pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH xs <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 56),56))
      [(word pc,LENGTH ht_pair_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH xs)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_pair_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH xs);base] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base xs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_pair_result xs (ht_read_pair (LENGTH xs) (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56))])`,
  REWRITE_TAC[ALL;fst HT_PAIR_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PAIR_EXEC [1;2;3;4;5;6] THEN
  HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_pair_mc,HT_PAIR_EXEC,46,ht_fetch_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FETCH_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`xs:int64 list`;`base:int64`;
    `pc + 46`;`word_sub stack (word 40):int64`;`word(pc+14):int64`] 7 THEN
  ASM_CASES_TAC `ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_fetch_result]) THEN
                            ASSUME_TAC th) THEN
    HT_PAIR_POP_TAC THEN
    X86_STEPS_TAC HT_PAIR_EXEC [15;16] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_read_pair;ht_bind;ht_pair_result];ALL_TAC] THEN
  SUBGOAL_THEN
   `?i ys. ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = SOME(i,ys)`
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list))`,
              `p:(num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_READ_TRAIL) THEN
  SUBGOAL_THEN `LENGTH (zs:byte list) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
  UNDISCH_TAC `ht_fetch_result xs (ht_read_index (LENGTH xs) (MAP val (bs:byte list))) s7` THEN
  ASM_REWRITE_TAC[ht_fetch_result;LENGTH_MAP] THEN STRIP_TAC THEN
  HT_PAIR_POP_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_PAIR_EXEC [15;16;17] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s17 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s17 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 56):int64,56)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 56):int64,56) (a:int64,LENGTH(bs:byte list))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_pair_mc,HT_PAIR_EXEC,46,ht_fetch_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FETCH_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`tbl:int64`;
    `xs:int64 list`;`base:int64`;`pc + 46`;`word_sub stack (word 16):int64`;
    `word(pc+37):int64`] 18 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN DISCH_THEN (fun th -> REWRITE_TAC[GSYM th]) THEN
  UNDISCH_TAC `ht_fetch_result xs
     (ht_read_index (LENGTH xs) (MAP val (zs:byte list))) s18` THEN
  FIRST_ASSUM (fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       fst(strip_comb(lhs(concl th))) = `ht_read_index` then
      REWRITE_TAC[ht_read_pair;th;ht_bind] else failwith "first reference") THEN
  SPEC_TAC (`ht_read_index (LENGTH(xs:int64 list)) (MAP val (zs:byte list))`,
            `p:(num#num list)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_fetch_result;ht_pair_result;ht_bind] THEN
  REPEAT STRIP_TAC THEN X86_STEPS_TAC HT_PAIR_EXEC [19;20] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_PAIR_EXEC [21] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
