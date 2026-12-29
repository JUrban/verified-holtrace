(* Construct the VM file descriptors from the engine's inputs. The
   directory starts with the caller's goals pointer and length. Every
   later slot can start with arbitrary bytes. The scan uses the space
   immediately after the final descriptor. *)
needs "../../proof/index.ml";;

let ht_deck_mc = define_assert_from_elf "ht_deck_mc" "../deck.o"
 [0x48;0x89;0xd8;0x31;0xf6;0x4d;0x85;0xf6;0x74;0x0e;0x4a;0x8d;0x44;
  0x33;0xff;0x4c;0x89;0xe6;0x4c;0x29;0xf6;0x48;0xff;0xc6;0x48;0x89;
  0x47;0x10;0x48;0x89;0x77;0x18;0x48;0x8b;0x45;0x00;0x48;0x89;0x47;
  0x30;0x48;0x8b;0x45;0x08;0x48;0x01;0xc0;0x48;0x89;0x47;0x38;0x48;
  0x8b;0x45;0x20;0x48;0x89;0x47;0x40;0x48;0x8b;0x45;0x28;0x48;0x01;
  0xc0;0x48;0x89;0x47;0x48;0x48;0x8b;0x45;0x30;0x48;0x89;0x47;0x50;
  0x48;0x8b;0x45;0x38;0x48;0x01;0xc0;0x48;0x89;0x47;0x58;0x48;0x8b;
  0x45;0x40;0x48;0x89;0x47;0x60;0x48;0x8b;0x45;0x48;0x48;0x01;0xc0;
  0x48;0x89;0x47;0x68;0x4c;0x8b;0x55;0x50;0x4c;0x8d;0x5f;0x70;0x48;
  0x8b;0x75;0x58;0x48;0x83;0xc6;0x06;0x48;0x89;0xf0;0x48;0xc1;0xe0;
  0x04;0x48;0x8d;0x44;0x07;0x10;0x48;0x89;0x47;0x20;0x4c;0x3b;0x5f;
  0x20;0x74;0x1b;0x49;0x8b;0x02;0x49;0x89;0x03;0x49;0x8b;0x42;0x08;
  0x48;0x01;0xc0;0x49;0x89;0x43;0x08;0x49;0x83;0xc2;0x10;0x49;0x83;
  0xc3;0x10;0xeb;0xdf];;

let HT_DECK_EXEC = X86_MK_EXEC_RULE ht_deck_mc;;

let ht_deck_bytes = new_recursive_definition list_RECURSION
 `(ht_deck_bytes [] = []) /\
  (ht_deck_bytes (CONS r rs) =
    APPEND (bytelist_of_num 8 (val (FST r:int64)))
      (APPEND (bytelist_of_num 8 (val (SND r:int64))) (ht_deck_bytes rs)))`;;

let ht_deck_double = new_definition
 `ht_deck_double (r:int64#int64) = (FST r,word_add (SND r) (SND r))`;;

let HT_DECK_LENGTH = prove
 (`!rs. LENGTH (ht_deck_bytes rs) = 16 * LENGTH rs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_deck_bytes;LENGTH_APPEND;LENGTH;LENGTH_BYTELIST_OF_NUM]
  THEN ARITH_TAC);;

let HT_DECK_WORD = prove
 (`!s p x. ht_input s p (bytelist_of_num 8 (val(x:int64))) <=>
           read (memory :> bytes64 p) s = x`,
  REWRITE_TAC[ht_input;bytelist;READ_COMPONENT_COMPOSE;through;read;LENGTH_BYTELIST_OF_NUM] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM VAL_EQ] THEN
  REWRITE_TAC[BYTES64_WBYTES;VAL_READ_WBYTES;DIMINDEX_64;ARITH] THEN
  EQ_TAC THENL [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`);SIMP_TAC[]] THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_64;
    CONV_RULE NUM_REDUCE_CONV (ISPECL [`p:int64`;`8`] READ_BYTES_BOUND)]);;

let HT_DECK_CONS = prove
 (`!p r rs s. ht_input s p (ht_deck_bytes (CONS r rs)) <=>
      read (memory :> bytes64 p) s = FST r /\
      read (memory :> bytes64 (word_add p (word 8))) s = SND r /\
      ht_input s (word_add p (word 16)) (ht_deck_bytes rs)`,
  REWRITE_TAC[ht_deck_bytes;HT_INPUT_APPEND;LENGTH_BYTELIST_OF_NUM;HT_DECK_WORD;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]);;

let ht_deck_loop_spec =
 `!rows a b f pc.
    16 * LENGTH rows < 2 EXP 64 /\
    nonoverlapping (b,16 * LENGTH rows) (a,16 * LENGTH rows) /\
    nonoverlapping (b,16 * LENGTH rows) (word pc,173) /\
    nonoverlapping (b,16 * LENGTH rows) (word_add f (word 32),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_deck_mc /\
          read RIP s = word(pc + 140) /\ read R10 s = a /\ read R11 s = b /\ read RDI s = f /\
          read (memory :> bytes64 (word_add f (word 32))) s = word_add b (word(16 * LENGTH rows)) /\
          ht_input s a (ht_deck_bytes rows))
     (\s. read RIP s = word(pc + 173) /\
          ht_input s b (ht_deck_bytes (MAP ht_deck_double rows)))
     (MAYCHANGE [RIP;R10;R11;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(b,16 * LENGTH rows)])`;;

let HT_DECK_LOOP = prove
 (ht_deck_loop_spec,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;MAP;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ARITH;WORD_ADD_0;ht_deck_bytes;ht_input;LENGTH;GSYM bytes_loaded;bytes_loaded_nil] THEN
    X86_SIM_TAC HT_DECK_EXEC [1;2];ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 140`
   `\s. read R10 s = word_add a (word 16) /\ read R11 s = word_add b (word 16) /\ read RDI s = f /\
        read (memory :> bytes64 (word_add f (word 32))) s =
          word_add (word_add b (word 16)) (word(16 * LENGTH t)) /\
        read (memory :> bytes64 b) s = FST h /\
        read (memory :> bytes64 (word_add b (word 8))) s = word_add (SND h) (SND h) /\
        ht_input s (word_add a (word 16)) (ht_deck_bytes t)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HT_DECK_CONS;ht_input;HT_DECK_LENGTH] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DECK_EXEC [1] THEN
    SUBGOAL_THEN `~((word(16 * SUC(LENGTH(t:(int64#int64)list))):int64) = word 0)`
       (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;WORD_NEG_EQ_0;th])) THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_DECK_EXEC (2--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `16 * SUC n = 16 + 16 * n`];
    FIRST_X_ASSUM (MP_TAC o SPECL [`word_add a (word 16):int64`;`word_add b (word 16):int64`;`f:int64`;`pc:num`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[ASM_ARITH_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    REWRITE_TAC[HT_DECK_CONS;ht_deck_double;SOME_FLAGS;FST;SND] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_DECK_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[]]);;

let ht_deck_pair = new_definition
 `ht_deck_pair f k (x:int64#int64) s <=>
    read (memory :> bytes64 (word_add f (word k))) s = FST x /\
    read (memory :> bytes64 (word_add f (word(k+8)))) s = SND x`;;

let ht_deck_source = new_definition
 `ht_deck_source cfg g e c i src n s <=>
    ht_deck_pair cfg 0 g s /\ ht_deck_pair cfg 32 e s /\
    ht_deck_pair cfg 48 c s /\ ht_deck_pair cfg 64 i s /\
    ht_deck_pair cfg 80 (src,word n) s`;;

let ht_deck_edge = new_definition
 `ht_deck_edge (a:int64) (raw:int64) (total:int64) =
    if raw = word 0 then (a,word 0:int64)
    else word_sub (word_add a raw) (word 1),word_add (word_sub total raw) (word 1)`;;

let ht_deck_head = new_definition
 `ht_deck_head f a raw total g e c i n s <=>
    read RSI s = word(6+n) /\
    ht_deck_pair f 16 (ht_deck_edge a raw total) s /\
    read (memory :> bytes64 (word_add f (word 32))) s =
      word_add (word_add f (word 112)) (word(16*n)) /\
    ht_deck_pair f 48 (ht_deck_double g) s /\ ht_deck_pair f 64 (ht_deck_double e) s /\
    ht_deck_pair f 80 (ht_deck_double c) s /\ ht_deck_pair f 96 (ht_deck_double i) s`;;

let ht_deck_fixed_spec =
 `!a raw total f cfg g e c i src n pc.
    nonoverlapping (word_add f (word 16),96) (word pc,173) /\
    nonoverlapping (word_add f (word 16),96) (cfg,96)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_deck_mc /\ read RIP s = word pc /\
          read RBX s = a /\ read R14 s = raw /\ read R12 s = total /\
          read RDI s = f /\ read RBP s = cfg /\ ht_deck_source cfg g e c i src n s)
     (\s. read RIP s = word(pc + 140) /\ read R10 s = src /\ read R11 s = word_add f (word 112) /\
          ht_deck_head f a raw total g e c i n s)
     (MAYCHANGE [RIP;R10;R11;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add f (word 16),96)])`;;

let HT_DECK_FIXED = prove
 (ht_deck_fixed_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 24`
   `\s. read RAX s = FST(ht_deck_edge a raw total) /\ read RSI s = SND(ht_deck_edge a raw total) /\
        read RDI s = f /\ read RBP s = cfg /\ ht_deck_source cfg g e c i src n s` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_deck_edge;ht_deck_source;ht_deck_pair;ARITH;WORD_ADD_0] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DECK_EXEC (1--3) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;WORD_AND_REFL]) THEN
    ASM_CASES_TAC `raw:int64 = word 0` THEN
    FIRST_ASSUM (fun h -> if concl h = `raw:int64 = word 0` || concl h = `~(raw:int64 = word 0)`
        then RULE_ASSUM_TAC(REWRITE_RULE[h]) THEN ASSUME_TAC h else failwith "raw") THENL
     [X86_STEPS_TAC HT_DECK_EXEC [4];X86_STEPS_TAC HT_DECK_EXEC (4--8)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[FST;SND;MULT_CLAUSES;WORD_ADD;WORD_VAL;
      GSYM (WORD_REDUCE_CONV `word_neg(word 1:int64)`)] THEN CONV_TAC WORD_RULE;
    REWRITE_TAC[ht_deck_source;ht_deck_head;ht_deck_pair;ht_deck_double;FST;SND;WORD_ADD_0;ARITH] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DECK_EXEC (1--30) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD;WORD_VAL] THEN
    CONV_TAC WORD_RULE]);;

let ht_deck_space = new_definition
 `ht_deck_space pc (f:int64) cfg src n <=>
    112 + 16 * n < 2 EXP 64 /\
    nonoverlapping (word_add f (word 16),96 + 16 * n) (word pc,173) /\
    nonoverlapping (word_add f (word 16),96 + 16 * n) (cfg,96) /\
    nonoverlapping (word_add f (word 16),96 + 16 * n) (src,16 * n)`;;

let ht_deck_post = new_definition
 `ht_deck_post pc f a raw total g e c i rows s <=>
    read RIP s = word(pc + 173) /\
    ht_deck_head f a raw total g e c i (LENGTH rows) s /\
    ht_input s (word_add f (word 112)) (ht_deck_bytes (MAP ht_deck_double rows))`;;

let ht_deck_code_spec =
 `!a raw total f cfg g e c i src rows pc.
    ht_deck_space pc f cfg src (LENGTH rows)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_deck_mc /\ read RIP s = word pc /\
          read RBX s = a /\ read R14 s = raw /\ read R12 s = total /\
          read RDI s = f /\ read RBP s = cfg /\ ht_deck_source cfg g e c i src (LENGTH rows) s /\
          ht_input s src (ht_deck_bytes rows))
     (ht_deck_post pc f a raw total g e c i rows)
     (MAYCHANGE [RIP;R10;R11;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add f (word 16),96 + 16 * LENGTH rows)])`;;

let HT_DECK_CODE = prove
 (ht_deck_code_spec,
  REWRITE_TAC[ht_deck_space;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 140`
    `\s. read R10 s = src /\ read R11 s = word_add f (word 112) /\ read RDI s = f /\
         ht_deck_head f a raw total g e c i (LENGTH rows) s /\ ht_input s src (ht_deck_bytes rows)` THEN
  CONJ_TAC THENL
   [MP_TAC (SPECL [`a:int64`;`raw:int64`;`total:int64`;`f:int64`;`cfg:int64`;
      `g:int64#int64`;`e:int64#int64`;`c:int64#int64`;`i:int64#int64`;`src:int64`;
      `LENGTH(rows:(int64#int64)list)`;`pc:num`] HT_DECK_FIXED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS;ht_input;HT_DECK_LENGTH] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_DECK_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[];
    MP_TAC (SPECL [`rows:(int64#int64)list`;`src:int64`;`word_add f (word 112):int64`;
                    `f:int64`;`pc:num`] HT_DECK_LOOP) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[ASM_ARITH_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS;ht_deck_head;ht_deck_pair;ARITH] THEN
    ENSURES_SUBLEMMA_TAC (MATCH_MP bytes_loaded_update (fst HT_DECK_EXEC)) "s0" "s1" THEN
    ASM_REWRITE_TAC[ht_deck_post;ht_deck_head;ht_deck_pair;ARITH]]);;
