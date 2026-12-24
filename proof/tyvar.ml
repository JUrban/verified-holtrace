(* The name interner and type publisher share the stack. The latter is
   entered by fallthrough so no further argument copying is needed. *)
needs "../../proof/publish.ml";;
needs "../../proof/name.ml";;

let ht_tyvar_mc = define_assert_from_elf "ht_tyvar_mc" "../tyvar.o"
 ([0xe8;0xb5;0x00;0x00;0x00;0x48;0x85;0xc0;0x0f;0x84;0xab;0x00;
   0x00;0x00;0x49;0x89;0xd3;0x48;0xc1;0xe0;0x1f;0x48;0xb9;0x00;
   0x00;0x00;0x00;0x00;0x00;0x00;0x40;0x48;0x01;0xc1;0x48;0x8b;
   0x7c;0x24;0x18;0x48;0x8b;0x74;0x24;0x20;0x48;0x8b;0x54;0x24;
   0x28;0x4c;0x8b;0x44;0x24;0x30;0x4c;0x8b;0x4c;0x24;0x38]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_publish_mc)))
  @ [0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_name_mc))));;

let HT_TYVAR_EXEC = X86_MK_EXEC_RULE ht_tyvar_mc;;

let HT_READ_TYVAR = prove
 (`!us xs text. ht_symbol xs = SOME text ==>
     ht_read_tyline us (CONS 97 xs) = SOME(Tyvar text)`,
  REWRITE_TAC[ht_read_tyline;ht_text;ht_ascii;MAP;CONS_11;HD;TL;NOT_CONS_NIL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind]);;

let ht_tyvar_post = new_definition
 `ht_tyvar_post names types us ns ks bs nb nc nh base cap tbl slots limit s <=>
   (read RAX s = word 0 /\ (bs = [] \/ nc < LENGTH ns + LENGTH bs)) \/
   (?names' ns' ty.
       ht_read_tyline us (CONS 97 (MAP val bs)) = SOME ty /\
       ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s /\
       ht_graph ht_namekey names' ns' /\ (!i x. names i x ==> names' i x) /\
       LENGTH ns' = val(read R11 s) /\
       ht_type_post names' types us ks ty base cap tbl slots limit s)`;;

let ht_tyvar_spec =
 `!names types us ns ks bs a nb nc nh base cap tbl slots ws limit pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_entries (ht_type_slot types) us ws /\
    LENGTH bs < 2 EXP 64 /\ LENGTH ns <= nc /\ nc < 2 EXP 31 /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    nonoverlapping (word pc,LENGTH ht_tyvar_mc) (word_sub stack (word 40),40) /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALL (nonoverlapping (slots,8*limit)) [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_tyvar_mc);(word_sub stack (word 40),104)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)] /\
    ALL (nonoverlapping (a,LENGTH bs))
      [(word_sub stack (word 40),40);(nb,16*nc);(nh,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tyvar_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word(LENGTH ws) /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word limit /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ks) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = tbl /\
           read (memory :> bytes64 (word_add stack (word 56))) s = slots /\
           C_ARGUMENTS [a;word(LENGTH bs);nb;word(LENGTH ns);word nc;nh] s /\
           ht_input s a bs /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_tyvar_post names types us ns ks bs nb nc nh base cap tbl slots limit s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40))] ,,
       MAYCHANGE [memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28));
                  memory :> bytes(slots,8*limit)])`;;

let HT_TYVAR_DECLARATION = prove
 (ht_tyvar_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_TYVAR_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;ht_arena;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYVAR_EXEC [1] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tyvar_mc,HT_TYVAR_EXEC,186,ht_name_mc,
       REWRITE_RULE[ht_input;HT_STORAGE;ht_heads] HT_NAME_CONTRACT)
   [`names:num->string->bool`;`bs:byte list`;`a:int64`;`ns:int64 list`;`nb:int64`;
    `nc:num`;`nh:int64`;`pc + 186`;`word_sub stack (word 8):int64`;`word(pc+5):int64`] 2 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_symbol_post names (ns:int64 list) (bs:byte list) nc nb nh s2` THEN
  ASM_CASES_TAC `val(read RAX s2) = 0` THEN ASM_REWRITE_TAC[ht_symbol_post] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `read RAX s2 = word 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ_0];ALL_TAC] THEN
    X86_STEPS_TAC HT_TYVAR_EXEC [3;4;5] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_tyvar_post];ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `id = val(read RAX s2)` THEN
  SUBGOAL_THEN `read RAX s2 = word id /\ read RDX s2 = word(LENGTH(ks':int64 list))`
      STRIP_ASSUME_TAC THENL [EXPAND_TAC "id" THEN ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  SUBGOAL_THEN `val(word id:int64) = id /\ ~(id=0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "id" THEN REWRITE_TAC[WORD_VAL];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `LENGTH (ks':int64 list) = val(read RDX s2)` THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `val(read RAX s2) = id` THEN DISCH_THEN(K ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_dictionary;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC HT_TYVAR_EXEC (3--13) THEN
  SUBGOAL_THEN
   `word_add (word 4611686018427387904) (word_shl (word id) 31) = ht_pack 1 id 0`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ht_pack] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (names':num->string->bool) /\
                ht_graph (ht_tykey names') types ks /\
                ht_tykey names' types (ht_pack 1 id 0) (Tyvar text)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[ht_graph] (ASSUME `ht_graph ht_namekey names' ks'`)));MATCH_MP_TAC HT_TYPES_EXTEND THEN
      EXISTS_TAC `names:num->string->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ht_tykey] THEN MAP_EVERY EXISTS_TAC [`1`;`id:num`;`0`] THEN
      ASM_REWRITE_TAC[ht_tyshape] THEN
      SUBGOAL_THEN `id <= LENGTH(ks':int64 list)` ASSUME_TAC THENL
       [ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND
         (CONJ (ASSUME `ht_graph ht_namekey names' ks'`)
               (ASSUME `(names':num->string->bool) id text`))));ASM_ARITH_TAC]];
    ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 1 id 0`] HT_HASH_BOUND) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tyvar_mc,HT_TYVAR_EXEC,59,ht_publish_mc,
      REWRITE_RULE[HT_STORAGE;ht_heads;ht_arena] HT_PUBLISH_TYPE)
   [`names':num->string->bool`;`types:num->type->bool`;`us:type list`;`Tyvar text`;
    `ks:int64 list`;`ht_pack 1 id 0`;`base:int64`;`cap:num`;`tbl:int64`;`slots:int64`;
    `ws:int64 list`;`limit:num`;`pc + 59`;`stack:int64`;`ra:int64`] 14 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_tyvar_post] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
   [`names':num->string->bool`;`ks':int64 list`;`Tyvar text`] THEN
  ASM_SIMP_TAC[HT_READ_TYVAR;ht_dictionary;HT_STORAGE;ht_heads] THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;
