(* Connect pure b payloads to type syntax and a committed wire slot. *)
needs "../../proof/tycon.ml";;
needs "../../proof/publish.ml";;

let ht_constructor_mc = define_assert_from_elf "ht_constructor_mc" "../constructor.o"
 ([0x48;0x8b;0x4c;0x24;0x08;0x4c;0x8b;0x44;0x24;0x38;0xe8;0xa7;
   0x00;0x00;0x00;0x48;0x83;0xf8;0xff;0x0f;0x84;0x9a;0x00;0x00;
   0x00;0x48;0x89;0xc1;0x48;0x8b;0x7c;0x24;0x18;0x48;0x8b;0x74;
   0x24;0x20;0x48;0x8b;0x54;0x24;0x28;0x4c;0x8b;0x44;0x24;0x30;
   0x4c;0x8b;0x4c;0x24;0x38]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_publish_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tycon_mc))));;

let HT_CONSTRUCTOR_EXEC = X86_MK_EXEC_RULE ht_constructor_mc;;

let HT_TYPE_SLOT_ID = prove
 (`!names types us ks ws i.
    ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_entries (ht_type_slot types) us ws /\ i < LENGTH us
    ==> types (val (EL i ws)) (EL i us) /\ val(EL i ws) < 2 EXP 31`,
  REWRITE_TAC[ht_entries;ht_type_slot] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `id:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(MATCH_MP HT_GRAPH_BOUND
    (CONJ (ASSUME `ht_graph (ht_tykey names) types ks`)
          (ASSUME `(types:num->type->bool) id (EL i us)`))) THEN
  DISCH_TAC THEN SUBGOAL_THEN `id < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC]);;

let HT_TYPE_KEY_VALID = prove
 (`!names types k ty. ht_tykey names types k ty ==> ~(k = word 18446744073709551615)`,
  REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag < 3` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_tyshape names types ty tag a b` THEN
    STRUCT_CASES_TAC (SPEC `ty:type` (cases "type")) THEN
    REWRITE_TAC[ht_tyshape] THEN ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ;HT_PACK_VAL;WORD_REDUCE_CONV `val(word 18446744073709551615:int64)`] THEN
  ASM_ARITH_TAC);;

let HT_TYCON_KEYS = prove
 (`!names types us ks ws xs.
    ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_entries (ht_type_slot types) us ws ==>
    (ht_tycon_key ws xs = NONE /\ ht_read_tyline us (CONS 98 xs) = NONE) \/
    (?k ty. ht_tycon_key ws xs = SOME k /\
            ht_read_tyline us (CONS 98 xs) = SOME ty /\ ht_tykey names types k ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (ws:int64 list) = LENGTH (us:type list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_tycon_key;ht_read_tyline;ht_read_fun;ht_fun_key;
                  ht_text;ht_ascii;MAP;CONS_11;HD;TL;NOT_CONS_NIL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `xs:num list = [48;98;111;111;108]` THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`word 0:int64`;`Bool`] THEN
    ASM_REWRITE_TAC[ht_tykey] THEN MAP_EVERY EXISTS_TAC [`0`;`0`;`0`] THEN
    REWRITE_TAC[ht_tyshape;ht_pack] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `xs:num list = [48;105;110;100]` THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`word 1:int64`;`Ind`] THEN
    ASM_REWRITE_TAC[ht_tykey;CONS_11] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY EXISTS_TAC [`0`;`0`;`1`] THEN
    REWRITE_TAC[ht_tyshape;ht_pack] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  MP_TAC(ISPEC `ht_read_mag xs` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_bind] THEN
  ASM_CASES_TAC `n = 2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ht_read_pair (LENGTH(us:type list)) ys` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `zs:num list` ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ht_bind] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o MATCH_MP HT_INDICES o REWRITE_RULE[HT_READ_PAIR]) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `us:type list`;`ks:int64 list`;`ws:int64 list`;t] HT_TYPE_SLOT_ID))
      [`i:num`;`j:num`] THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_tykey] THEN
  MAP_EVERY EXISTS_TAC [`2`;`val(EL i (ws:int64 list))`;`val(EL j (ws:int64 list))`] THEN
  ASM_REWRITE_TAC[ht_tyshape] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_constructor_post = new_definition
 `ht_constructor_post names types us ks bs base cap tbl slots limit s <=>
   (read RAX s = word 0 /\ ht_read_tyline us (CONS 98 (MAP val bs)) = NONE) \/
   (?ty. ht_read_tyline us (CONS 98 (MAP val bs)) = SOME ty /\
         ht_type_post names types us ks ty base cap tbl slots limit s)`;;

let ht_constructor_spec =
 `!names types us ks bs a classes base cap tbl slots ws limit pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    ht_entries (ht_type_slot types) us ws /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 80),80))
      [(word pc,LENGTH ht_constructor_mc);(a,LENGTH bs);(classes,512)] /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALL (nonoverlapping (slots,8*limit)) [(base,16*cap);(tbl,8*(2 EXP 24))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_constructor_mc);(word_sub stack (word 80),144)]
      [(base,16*cap);(tbl,8*(2 EXP 24));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_constructor_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word(LENGTH ws) /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word limit /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ks) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = tbl /\
           read (memory :> bytes64 (word_add stack (word 56))) s = slots /\
           C_ARGUMENTS [a;word(LENGTH bs);classes] s /\
           ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 24) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_constructor_post names types us ks bs base cap tbl slots limit s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_sub stack (word 72));
                  memory :> bytes64 (word_sub stack (word 80))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 24));
                  memory :> bytes(slots,8*limit)])`;;

let HT_CONSTRUCTOR_DECLARATION = prove
 (ht_constructor_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_CONSTRUCTOR_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (ws:int64 list) <= 2 EXP 61 /\ LENGTH (ks:int64 list) < 2 EXP 31`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CONSTRUCTOR_EXEC [1;2;3] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_constructor_mc,HT_CONSTRUCTOR_EXEC,182,ht_tycon_mc,
     REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_TYCON_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`classes:int64`;`ws:int64 list`;`slots:int64`;
    `pc + 182`;`word_sub stack (word 8):int64`;`word(pc+15):int64`] 4 THEN
  HT_ARGS_STACK_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;
                `ks:int64 list`;`ws:int64 list`;`MAP val (bs:byte list)`] HT_TYCON_KEYS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ht_tycon_key ws (MAP val (bs:byte list)) = NONE`;ht_key_word]) THEN
    X86_STEPS_TAC HT_CONSTRUCTOR_EXEC [5;6;7;8] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_constructor_post];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TYPE_KEY_VALID) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ht_tycon_key ws (MAP val (bs:byte list)) = SOME k`;ht_key_word]) THEN
  X86_STEPS_TAC HT_CONSTRUCTOR_EXEC [5] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;
                              ASSUME `~(k:int64 = word 18446744073709551615)`]) THEN
  X86_STEPS_TAC HT_CONSTRUCTOR_EXEC (6--12) THEN
  ASSUME_TAC(SPECL [`cap:num`;`k:int64`] HT_HASH_BOUND) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_constructor_mc,HT_CONSTRUCTOR_EXEC,53,ht_publish_mc,
      REWRITE_RULE[HT_STORAGE;ht_heads;ht_arena] HT_PUBLISH_TYPE)
   [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;`ty:type`;
    `ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;`tbl:int64`;`slots:int64`;
    `ws:int64 list`;`limit:num`;`pc + 53`;`stack:int64`;`ra:int64`] 13 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_constructor_post] THEN
  DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[]);;
