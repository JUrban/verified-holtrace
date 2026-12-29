(* The number of operators includes ind. The general case consumes
   the next index above the two pinned operators, even when either
   pinned declaration has not yet occurred. *)
needs "../../proof/tycon.ml";;
needs "../../proof/full_parse.ml";;

let ht_opindex_mc = define_assert_from_elf "ht_opindex_mc" "../opindex.o"
 ([0xe8;0x56;0x00;0x00;0x00;0x48;0x83;0xf8;0x01;0x74;0x4d;0x48;
   0xb9;0x6c;0x6f;0x6f;0x62;0x01;0x00;0x00;0x00;0x48;0x39;0xc8;
   0x74;0x3e;0xb9;0x6e;0x75;0x66;0x01;0x48;0x39;0xc8;0x74;0x34;
   0xb9;0x64;0x6e;0x69;0x01;0x48;0x39;0xc8;0x74;0x2a;0x48;0xb9;
   0x64;0x6f;0x72;0x70;0x01;0x00;0x00;0x00;0x48;0x39;0xc8;0x74;
   0x0f;0xb9;0x6d;0x75;0x6e;0x01;0x48;0x39;0xc8;0x74;0x0b;0x48;
   0x8d;0x42;0x02;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3;0xb8;0x02;
   0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_token_mc))));;

let HT_OPINDEX_EXEC = X86_MK_EXEC_RULE ht_opindex_mc;;

let ht_opnumber = new_definition
 `ht_opnumber n xs:int64 =
    if xs = ht_text "" \/ xs = ht_text "bool" \/ xs = ht_text "fun" \/ xs = ht_text "ind"
    then word 0 else if xs = ht_text "prod" then word 1 else if xs = ht_text "num" then word 2
    else word (n + 2)`;;

let ht_opindex_spec =
 `!bs a n pc stack ra.
    LENGTH bs < 2 EXP 64 /\
    nonoverlapping (word_sub stack (word 8),8) (word pc,LENGTH ht_opindex_mc) /\
    nonoverlapping (word_sub stack (word 8),8) (a,LENGTH bs)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_opindex_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word n /\ ht_input s a bs)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = ht_opnumber n (MAP val bs))
      (MAYCHANGE [RIP;RSP;RAX;RCX;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`;;

let ht_opindex_test i key =
  let term = mk_list(map mk_small_numeral key,`:num`) in
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;ht_keyword key]) THEN
  ASM_CASES_TAC (mk_eq(`MAP val (bs:byte list)`,term)) THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_OPINDEX_EXEC [i;i+1;i+2] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    X86_STEPS_TAC HT_OPINDEX_EXEC [i]];;

let HT_OPINDEX_MACHINE = prove
 (ht_opindex_spec,
  REWRITE_TAC[fst HT_OPINDEX_EXEC;SOME_FLAGS;ht_input;ht_opnumber;ht_text;ht_ascii;MAP] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CONV_TAC NUM_REDUCE_CONV THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [1] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_opindex_mc,HT_OPINDEX_EXEC,91,ht_token_mc,REWRITE_RULE[ht_input] HT_TOKEN_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`pc + 91`;
    `word_sub stack (word 8):int64`;`word(pc+5):int64`] 2 THEN
  HT_ARGS_STACK_TAC THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [3] THEN ht_opindex_test 4 [] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [5;6] THEN ht_opindex_test 7 [98;111;111;108] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [8;9] THEN ht_opindex_test 10 [102;117;110] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [11;12] THEN ht_opindex_test 13 [105;110;100] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [14;15] THEN ht_opindex_test 16 [112;114;111;100] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [17;18] THEN ht_opindex_test 19 [110;117;109] THEN
  X86_STEPS_TAC HT_OPINDEX_EXEC [20;21] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD]);;

let HT_OI_COUNT = prove
 (`!ds. LENGTH (ht_operators ds) = SUC (LENGTH (FILTER ht_subset_entry ds))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_operators;LENGTH;FILTER] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  ASM_REWRITE_TAC[ht_subset_entry;ht_tyops;APPEND;LENGTH]);;

let HT_OI_TEXT = prove
 (`!x y. ht_text x = ht_text y <=> x = y`,
  MESON_TAC[HT_TEXT]);;

let HT_OI_NUMBER = prove
 (`!ds (bs:byte list) name. ht_symbol (MAP val bs) = SOME name /\
     ~(ht_opnumber (LENGTH (ht_operators ds)) (MAP val bs) = word 0) ==>
    ~(name = "") /\ ~(name = "bool") /\ ~(name = "fun") /\ ~(name = "ind") /\
    ht_opnumber (LENGTH (ht_operators ds)) (MAP val bs) = word (ht_new_index ds name)`,
  REWRITE_TAC[HT_SYMBOL;ht_opnumber;ht_new_index;HT_OI_COUNT;ARITH_RULE `SUC n + 2 = 3 + n`] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[HT_OI_TEXT] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

let ht_indexed = new_definition
 `ht_indexed ds <=>
    !n k m. MEM (n,k,m) (ht_operators ds) ==>
      (k = 1 ==> n = "prod") /\ (k = 2 ==> n = "num") /\ k < LENGTH (ht_operators ds) + 2`;;

let HT_INDEXED_EMPTY = prove
 (`ht_indexed []`,
  REWRITE_TAC[ht_indexed;ht_operators;MEM;LENGTH;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HT_INDEXED_DEFINE = prove
 (`!ds n t. ht_indexed ds ==> ht_indexed (CONS (HDefine n t) ds)`,
  REWRITE_TAC[ht_indexed;ht_operators;ht_tyops;APPEND]);;

let HT_INDEXED_SUBSET = prove
 (`!ds n a r vs p. ht_indexed ds ==>
    ht_indexed (CONS (HSubset n (ht_new_index ds n) a r vs p) ds)`,
  REWRITE_TAC[ht_indexed;ht_operators;ht_tyops;APPEND;MEM;LENGTH;PAIR_EQ;ht_new_index;HT_OI_COUNT;FILTER;ht_subset_entry] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
   [ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ARITH_TAC;
    FIRST_ASSUM (fun th -> DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP th)) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let HT_INDEXED_FRESH = prove
 (`!ds n. ht_indexed ds /\ ~MEM n (MAP FST (ht_operators ds)) ==>
    ~MEM (ht_new_index ds n) (MAP (\d. FST (SND d)) (ht_operators ds))`,
  REWRITE_TAC[ht_indexed;MEM_MAP;EXISTS_PAIR_THM;FST;SND;ht_new_index;HT_OI_COUNT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [`opname:string`;`k:num`;`m:num`] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP th) THEN ASSUME_TAC th) MP_TAC) THEN
  SUBGOAL_THEN `~(n:string = opname)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[];ASM_ARITH_TAC]);;

let HT_OI_OPERATOR = prove
 (`!ds (bs:byte list) name. ht_indexed ds /\ ~MEM name (MAP FST (ht_operators ds)) /\
    ht_symbol (MAP val bs) = SOME name /\
    ~(ht_opnumber (LENGTH (ht_operators ds)) (MAP val bs) = word 0) ==>
    ht_operator_fresh ds name (ht_new_index ds name) /\
    ht_opnumber (LENGTH (ht_operators ds)) (MAP val bs) = word (ht_new_index ds name)`,
  REWRITE_TAC[ht_operator_fresh] THEN MESON_TAC[HT_OI_NUMBER;HT_INDEXED_FRESH]);;
