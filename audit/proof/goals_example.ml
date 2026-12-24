(* A fixed placement of the code, tables, files and stack. The actual
   file contents and return address are arbitrary. The example is a
   witness to the entry contract, with no premise on the machine state. *)
needs "../../proof/goals_memory.ml";;
needs "../../proof/goals_flat.ml";;

let ht_example_general = new_definition
 `ht_example_general tab (gs:byte list) (bs:byte list) (ra:int64) =
   [(1048932,rq_runtime_mc);(0x200000,tab);
    (0x7000000+16,bytelist_of_num 8 (val ra));
    (0x10000000,gs);(0x80000000,bs);
    (0x400000000,ht_deck_bytes [(word 0x10000000,word(LENGTH gs));
                                (word 0x80000000,word(LENGTH bs))])]`;;

let HT_EXAMPLE_GENERAL_SPACE = prove
 (`!gs bs tab ra.
    LENGTH gs <= 2 EXP 30 /\ LENGTH bs <= 8 * 2 EXP 30 /\ LENGTH tab <= 8*9775 ==>
    ht_flat_sorted 0 0x8000000000 (ht_example_general tab gs bs ra)`,
  REWRITE_TAC[ht_example_general;ht_flat_sorted;FST;SND;LENGTH_BYTELIST_OF_NUM;
              HT_DECK_LENGTH;fst RQ_RUNTIME_EXEC;LENGTH] THEN ARITH_TAC);;

let HT_EXAMPLE_GENERAL = prove
 (`!gs bs ra n p. ht_row_span 0 n p /\ n <= 9775 /\
    LENGTH gs <= 2 EXP 30 /\ LENGTH bs <= 8 * 2 EXP 30 ==>
    ?s. rq_native_entry 1048932 0x7000000 0x800000000 0x900000000 0x200000
          0x400000000 (2 EXP 40) gs [bs] s /\
        p(rq_decode_row (word 0x200000) (read memory s)) /\
        rq_get (read memory s) (0x7000000+16) = ra`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_ROW_IMAGE) THEN
  DISCH_THEN(X_CHOOSE_THEN `tab:byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`ht_example_general tab gs bs ra`;`0x8000000000`;`1048932`;
    `0x7000000`;`0x800000000`;`0x900000000`;`0x200000`;`0x400000000`;`2 EXP 40`;
    `word 0:int64`;`0`;`word 0:int64`;`word 0:int64`;`0`;`word 0:int64`;`1`] HT_FLAT_POPULATE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC HT_EXAMPLE_GENERAL_SPACE;ALL_TAC] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_flat_placed;ht_example_general;FST;SND;HT_DECK_WORD;HT_DECK_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN EXISTS_TAC `s:x86state` THEN
  ASM_SIMP_TAC[rq_get;GSYM READ_COMPONENT_COMPOSE] THEN MATCH_MP_TAC HT_FLAT_NATIVE THEN
  ASM_REWRITE_TAC[bytes_loaded;GSYM ht_input;LENGTH;ht_flat_fds;ARITH_RULE `SUC 0 = 1`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_flat_vm;rq_static;rq_outside] THEN CONV_TAC NUM_REDUCE_CONV;
    EXISTS_TAC `word 0x10000000:int64`;
    EXISTS_TAC `word 0x80000000:int64`] THEN
  ASM_REWRITE_TAC[ht_flat_fd;rq_static;rq_outside;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let ht_example_vec = new_definition
 `ht_example_vec (v:num->int16 list) k = word(0x400000+65536*k):int64,v k`;;

let ht_example_ax = new_definition
 `ht_example_ax v k = ht_example_vec v (k+1)`;;

let ht_example_pins = new_definition
 `ht_example_pins = [((word 0x330000:int64,[word 120:byte]),(word 0:int64,[]:int16 list),
                        (word 0:int64,[]:int16 list))]`;;

let ht_example_block = new_definition
 `ht_example_block v =
    ht_deck_bytes [ht_flat_word (ht_example_vec v 0);(word 0x310000,word 1);
      ht_flat_word (ht_example_ax v 0);ht_flat_word (ht_example_ax v 1);
      ht_flat_word (ht_example_ax v 2);(word 0x320000,word 1)]`;;

let ht_example_shorts = new_recursive_definition list_RECURSION
 `(ht_example_shorts [] = []) /\
  (ht_example_shorts (CONS (x:int16) xs) =
    APPEND (bytelist_of_num 2 (val x)) (ht_example_shorts xs))`;;

let HT_EXAMPLE_SHORTS = prove
 (`!xs. LENGTH(ht_example_shorts xs) = 2*LENGTH xs /\
    !s p. ht_input s p (ht_example_shorts xs) ==> ht_ex_words p xs s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_example_shorts;LENGTH;ht_ex_words;HT_INPUT_APPEND;
    LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;MULT_CLAUSES] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[ADD_AC] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN GEN_REWRITE_TAC I [GSYM VAL_EQ] THEN
    MATCH_MP_TAC HT_ROW_HALF THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `h:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16;ARITH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ht_example_vectors = new_definition
 `ht_example_vectors (v:num->int16 list) <=>
   LENGTH(v 0) <= 32768 /\ LENGTH(v 1) <= 32768 /\ LENGTH(v 2) <= 32768 /\
   LENGTH(v 3) <= 32768 /\ LENGTH(v 4) <= 32768`;;

let ht_example_stream = new_definition
 `ht_example_stream tab (gs:byte list) bs extra (ra:int64) v =
   [(1048576,ht_deck_mc);(1048576+173,ht_sheet_mc);(1048932,rq_runtime_mc);
    (0x110000,ht_reserve_mc);(0x110000+920,ht_scale_relay_mc);
    (0x110000+984,ht_start_data);(0x110000+1499,ht_startup_mc);
    (0x110000+1624,ht_typed_program ht_ten_tail);
    (0x200000,tab);(0x300000,ht_example_block v);
    (0x310000,ht_deck_bytes [(word 0x330000,word 1);(word 0,word 0);(word 0,word 0)]);
    (0x320000,ht_deck_bytes [ht_flat_word (ht_example_vec v 4)]);
    (0x330000,[word 120]);
    (0x400000,ht_example_shorts (v 0));(0x410000,ht_example_shorts (v 1));
    (0x420000,ht_example_shorts (v 2));(0x430000,ht_example_shorts (v 3));
    (0x440000,ht_example_shorts (v 4));
    (0x7000000+16,bytelist_of_num 8 (val(word 0x110000:int64)));
    (0x7000000+24,bytelist_of_num 8 (val ra));
    (0x10000000,gs);(0x80000000,APPEND bs extra);
    (0x400000000,ht_deck_bytes [(word 0x10000000,word(LENGTH gs))])]`;;

let ht_example_lengths =
 [fst HT_DECK_EXEC;fst HT_SHEET_EXEC;fst RQ_RUNTIME_EXEC;fst HT_RESERVE_EXEC;
  fst HT_SCALE_RELAY_EXEC;HT_START_DATA_LENGTH;fst HT_STARTUP_EXEC;HT_TYPED_LENGTH];;

let HT_EXAMPLE_STREAM_SPACE = prove
 (`!gs bs extra tab ra v.
    LENGTH gs <= 2 EXP 30 /\ LENGTH(APPEND bs extra) <= 8 * 2 EXP 30 /\
    LENGTH tab = 8*9775 /\ ht_example_vectors v ==>
    ht_flat_sorted 0 0x8000000000 (ht_example_stream tab gs bs extra ra v)`,
  REWRITE_TAC (ht_example_lengths @ [ht_example_stream;ht_example_block;ht_example_vectors;
    ht_flat_sorted;FST;SND;LENGTH_BYTELIST_OF_NUM;HT_DECK_LENGTH;
    CONJUNCT1(SPEC_ALL HT_EXAMPLE_SHORTS);LENGTH]) THEN ARITH_TAC);;

let ht_example_site = new_definition
 `ht_example_site gs bs extra v <=>
    ht_flat_space 0x100000 0x110000 0x7000000 0x800000000 0x900000000 0x200000
      0x400000000 (2 EXP 40) (word 0x10000000) gs (word 0x80000000) bs extra
      (word 0x8000000000) (word 0x300000) (word 0x400000) (v 0)
      (word 0x310000) ht_example_pins (ht_example_ax v)
      (word 0x320000) [ht_example_vec v 4] /\
    let vm = ht_arena_vm_writes 0x800000000 0x900000000 0x7000000 in
    let ctx = word 0x8000000000:int64 in
    let cfg = word 0x300000:int64 in
    let both = CONS (ctx,512) vm in
    nonoverlapping (ctx,512) (word 0x110000,920) /\
    nonoverlapping (ctx,512) (cfg,96) /\
    ALL (nonoverlapping (word 0x110000,LENGTH ht_reserve_mc)) vm /\
    ALL (nonoverlapping (cfg,96)) vm /\
    ALL (nonoverlapping (word(0x110000+920),LENGTH ht_scale_relay_mc)) both /\
    ht_vm_external ((0x110000+920)+579) (word(0x7000000+24)) (word 0x80000000)
      (APPEND bs extra) ctx (word 0x400000) (v 0) (word 0x310000) ht_example_pins
      (ht_example_ax v) (word 0x320000) [ht_example_vec v 4] 0x800000000 0x900000000 0x7000000`;;

let HT_EXAMPLE_SITE = prove
 (`!gs bs extra v. LENGTH gs <= 2 EXP 30 /\ LENGTH(APPEND bs extra) <= 8 * 2 EXP 30 /\
    ht_example_vectors v ==> ht_example_site gs bs extra v`,
  REWRITE_TAC[ht_example_vectors;LENGTH_APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC (ht_example_lengths @ [ht_example_site;ht_flat_space;ht_flat_vm;ht_flat_hold;
    ht_flat_writes;ht_flat_end;ht_deck_space;ht_arena_external;ht_vm_external;ht_arena_clear;
    ht_arena_vm_writes;ht_reserve_region;ht_scale_items;ht_td_vector_clear;ht_sg_clear;
    ht_example_ax;ht_example_vec;ht_example_pins;ht_pins_clear;ht_pin_bounds;ht_td_empty_row;
    ht_flat_vector;rq_static;rq_outside;LENGTH_APPEND;LENGTH;FST;SND;LET_DEF;LET_END_DEF;
    ALL;ALLPAIRS;PAIRWISE;HT_MAP_THREE;ARITH_RULE `i<SUC 0 <=> i=0`;FORALL_UNWIND_THM2;
    EL;HD;ht_pin_regions]) THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_ARITH_TAC);;

let HT_EXAMPLE_STATE = prove
 (`!gs bs extra ra v avx tab.
     LENGTH gs <= 2 EXP 30 /\ LENGTH(APPEND bs extra) <= 8 * 2 EXP 30 /\
     ht_example_vectors v /\ LENGTH tab = 8*9775 ==>
     ?s. ht_flat_stream 0x100000 0x110000 0x7000000 ra 0x800000000 0x900000000 0x200000
      0x400000000 (2 EXP 40) (word 0x10000000) gs (word 0x80000000) bs extra
      (word 0x8000000000) (word 0x300000) (word 0x400000) (v 0)
      (word 0x310000) ht_example_pins (ht_example_ax v)
      (word 0x320000) [ht_example_vec v 4] s /\
         ht_input s (word 0x200000) tab /\ read R15 s = avx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ht_example_stream tab gs bs extra ra v`;`0x8000000000`;`0x100000`;
    `0x7000000`;`0x800000000`;`0x900000000`;`0x200000`;`0x400000000`;`2 EXP 40`;
    `word 0x80000000:int64`;`LENGTH(APPEND (bs:byte list) extra)`;`word 0x8000000000:int64`;
    `word 0x300000:int64`;`LENGTH(bs:byte list)`;`avx:int64`;`0`] HT_FLAT_POPULATE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC HT_EXAMPLE_STREAM_SPACE THEN ASM_REWRITE_TAC[];ARITH_TAC];ALL_TAC] THEN
  REWRITE_TAC[ht_flat_placed;ht_example_stream;ht_example_block;FST;SND;HT_DECK_WORD;HT_DECK_CONS;
    ht_flat_word;ht_example_ax;ht_example_vec;GSYM WORD_ADD] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN EXISTS_TAC `s:x86state` THEN
  MP_TAC(SPECL [`gs:byte list`;`bs:byte list`;`extra:byte list`;`v:num->int16 list`] HT_EXAMPLE_SITE) THEN
  ASM_REWRITE_TAC[ht_example_site;LET_DEF;LET_END_DEF;ht_example_pins;ht_example_vec] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_flat_stream;ht_mapped_initial;LET_DEF;LET_END_DEF;rq_get;
    GSYM READ_COMPONENT_COMPOSE;bytes_loaded;GSYM ht_input] THEN
  REWRITE_TAC[ht_reserve_args;ht_reserve_empty;ht_pins;ht_pin_fields;ht_pin_at;
    ht_example_pins;ht_example_ax;ht_example_vec;ht_td_vectors;ht_td_vector;ht_sg_goal;
    ht_ex_words;ht_flat_fd;FST;SND;LENGTH;EL;HD;BYTES_LOADED_APPEND_CLAUSE;
    bytes_loaded;GSYM ht_input;HT_MAP_THREE;ARITH_RULE `i<SUC 0 <=> i=0`;
    FORALL_UNWIND_THM2;ht_clear_heads;ht_start_tail;ht_cell;ht_reserve_region;
    WORD_RULE `word_add (word_sub p (word 352)) (word 352):int64 = p`;
    WORD_RULE `word_add (word_sub p (word 352)) (word 360):int64 = word_add p (word 8)`;
    GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rq_static;rq_outside] THEN ASM_ARITH_TAC;ASM_ARITH_TAC;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  FIRST [MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL HT_EXAMPLE_SHORTS)) THEN ASM_REWRITE_TAC[];
         REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let HT_GOALS_STREAM_EXAMPLE = prove
 (`!gs bs extra ra v avx.
     LENGTH gs <= 2 EXP 30 /\ LENGTH(APPEND bs extra) <= 8 * 2 EXP 30 /\
     ht_example_vectors v ==>
     ?s. ht_goals_flat T 0x100000 0x7000000 ra gs [bs] s /\
         ht_flat_stream 0x100000 0x110000 0x7000000 ra 0x800000000 0x900000000 0x200000
      0x400000000 (2 EXP 40) (word 0x10000000) gs (word 0x80000000) bs extra
      (word 0x8000000000) (word 0x300000) (word 0x400000) (v 0)
      (word 0x310000) ht_example_pins (ht_example_ax v)
      (word 0x320000) [ht_example_vec v 4] s /\
         ht_echo_image (rq_decode_row (word 0x200000) (read memory s)) /\ read R15 s = avx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(MATCH_MP HT_ROW_IMAGE HT_SHEET_ROWS) THEN
  DISCH_THEN(X_CHOOSE_THEN `tab:byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HT_EXAMPLE_STATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:x86state` THEN ASM_SIMP_TAC[ht_goals_flat] THEN
  MAP_EVERY EXISTS_TAC [`0x110000`;`0x800000000`;`0x900000000`;`0x200000`;`0x400000000`;`2 EXP 40`;
    `word 0x10000000:int64`;`word 0x80000000:int64`;`bs:byte list`;`extra:byte list`;
    `word 0x8000000000:int64`;`word 0x300000:int64`;`word 0x400000:int64`;
    `(v:num->int16 list) 0`;`word 0x310000:int64`;`ht_example_pins`;
    `ht_example_ax v`;`word 0x320000:int64`;`[ht_example_vec v 4]`] THEN ASM_SIMP_TAC[]);;

let HT_GOALS_GENERAL_EXAMPLE = prove
 (`!gs bs ra. LENGTH gs <= 2 EXP 30 /\ LENGTH bs <= 8 * 2 EXP 30 ==>
    ?s. ht_goals_flat F 1048932 0x7000000 ra gs [bs] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gs:byte list`;`bs:byte list`;`ra:int64`;`9318`;`rq_image`] HT_EXAMPLE_GENERAL) THEN
  ASM_REWRITE_TAC[HT_GENERAL_ROWS;ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:x86state` THEN REWRITE_TAC[ht_goals_flat;ht_request_call] THEN
  MAP_EVERY EXISTS_TAC [`0x800000000`;`0x900000000`;`0x200000`;`0x400000000`;`2 EXP 40`] THEN
  ASM_REWRITE_TAC[ARITH]);;

let HT_GOALS_FLAT_EXISTS = prove
 (`!stream gs bs ra. LENGTH gs <= 2 EXP 30 /\ LENGTH bs < 8 * 2 EXP 30 ==>
    ?s. ht_goals_flat stream (if stream then 0x100000 else 1048932)
                       0x7000000 ra gs [bs] s`,
  GEN_TAC THEN BOOL_CASES_TAC `stream:bool` THEN REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`gs:byte list`;`bs:byte list`;`[word 10:byte]`;`ra:int64`;
       `\k:num. [word k:int16]`;`word 1:int64`] HT_GOALS_STREAM_EXAMPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ht_example_vectors;LENGTH_APPEND;LENGTH] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HT_GOALS_GENERAL_EXAMPLE THEN ASM_ARITH_TAC]);;

let HT_GOALS_ENTRY_EXISTS = prove
 (`!stream gs bs ra. LENGTH gs <= 2 EXP 30 /\ LENGTH bs < 8 * 2 EXP 30 ==>
    ?s. ht_goals_flat stream (if stream then 0x100000 else 1048932)
                       0x7000000 ra gs [bs] s /\
        ht_goals_entry stream (if stream then 0x100000 else 1048932)
                       0x7000000 ra gs [bs] s /\
        eventually x86 (ht_goals_return stream 0x7000000 ra gs) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_GOALS_FLAT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:x86state` ASSUME_TAC) THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> let entered = MATCH_MP HT_GOALS_FLAT_ENTRY th in
    ACCEPT_TAC(CONJ entered (MATCH_MP (REWRITE_RULE[hoare] HT_GOALS_CHECKER) entered))));;
