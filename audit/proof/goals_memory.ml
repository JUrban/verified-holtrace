(* Construct memory for a concrete layout. Segments carry actual byte
   lists, so their contents need no prior consistency assumption. The
   unused high addresses start out zero, including the 60 GiB arena. *)
needs "../../proof/goals_directory.ml";;

let ht_flat_sorted = new_recursive_definition list_RECURSION
 `(ht_flat_sorted l h [] <=> l <= h) /\
  (ht_flat_sorted l h (CONS x xs) <=>
    l <= FST x /\ ht_flat_sorted (FST x + LENGTH(SND x:byte list)) h xs)`;;

let ht_flat_loads = new_recursive_definition list_RECURSION
 `(ht_flat_loads m ([]:(num#byte list)list) <=> T) /\
  (ht_flat_loads m (CONS x xs) <=>
     rq_buffer m (word(FST x)) (SND x) /\ ht_flat_loads m xs)`;;

let HT_FLAT_SORTED = prove
 (`!xs l h. ht_flat_sorted l h xs ==> l <= h`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_flat_sorted] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN ASM_ARITH_TAC);;

let HT_FLAT_LOADS = prove
 (`!xs l h m u. ht_flat_sorted l h xs /\ h <= 2 EXP 64 /\ ht_flat_loads m xs /\
    (!i. l <= i /\ i < h ==> u(word i) = m(word i))
    ==> ht_flat_loads u xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_flat_sorted;ht_flat_loads] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP HT_FLAT_SORTED) THEN DISCH_TAC THEN
    UNDISCH_TAC `rq_buffer m (word(FST(h:num#byte list))) (SND h)` THEN
    REWRITE_TAC[rq_buffer;BYTES8_ELEMENT;READ_ELEMENT;GSYM WORD_ADD] THEN
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `FST(h:num#byte list)+j` o
      check (can (find_term (fun t -> t = `u:int64->byte`)) o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`FST(h:num#byte list)+LENGTH(SND h)`;`h':num`;`m:int64->byte`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let HT_FLAT_MEMORY = prove
 (`!xs l h. ht_flat_sorted l h xs /\ h <= 2 EXP 64 ==>
    ?m. ht_flat_loads m xs /\ (!i. h <= i /\ i < 2 EXP 64 ==> m(word i) = word 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_flat_sorted;ht_flat_loads] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `\p:int64. word 0:byte` THEN REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_FLAT_SORTED) THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`FST(h:num#byte list) + LENGTH(SND h)`;`h':num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:int64->byte` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\p:int64. if val p < FST(h:num#byte list) + LENGTH(SND h)
     then EL (val p - FST h) (SND h) else m p:byte` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rq_buffer;GSYM WORD_ADD;BYTES8_ELEMENT;READ_ELEMENT] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FST(h:num#byte list)+j < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ;DIMINDEX_64;LT_ADD_LCANCEL;ADD_SUB2];
    MATCH_MP_TAC HT_FLAT_LOADS THEN
    MAP_EVERY EXISTS_TAC [`FST(h:num#byte list)+LENGTH(SND h)`;`h':num`;`m:int64->byte`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD_EQ;DIMINDEX_64] THEN ASM_REWRITE_TAC[GSYM NOT_LE]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(i < FST(h:num#byte list)+LENGTH(SND h))` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD_EQ;DIMINDEX_64]]]);;

let HT_FLAT_INPUT = prove
 (`!bs s p. rq_buffer (read memory s) p bs ==> ht_input s p bs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_INPUT_CONS] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `rq_buffer (read memory s) p (CONS (h:byte) t)` THEN
    REWRITE_TAC[rq_buffer] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    SIMP_TAC[LENGTH;EL;HD;LT_0;WORD_ADD_0;READ_COMPONENT_COMPOSE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `rq_buffer (read memory s) p (CONS (h:byte) t)` THEN
    REWRITE_TAC[rq_buffer;LENGTH] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
    REWRITE_TAC[EL;TL;LT_SUC;ARITH_RULE `SUC n=1+n`;WORD_ADD;WORD_ADD_ASSOC]]);;

let ht_flat_placed = new_recursive_definition list_RECURSION
 `(ht_flat_placed s ([]:(num#byte list)list) <=> T) /\
  (ht_flat_placed s (CONS x xs) <=>
     ht_input s (word(FST x)) (SND x) /\ ht_flat_placed s xs)`;;

let HT_FLAT_PLACED = prove
 (`!xs s. ht_flat_loads (read memory s) xs ==> ht_flat_placed s xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_flat_placed;ht_flat_loads] THEN
  ASM_MESON_TAC[HT_FLAT_INPUT]);;

let HT_FLAT_ZERO = prove
 (`!n h p s. (!i. h <= i /\ i < 2 EXP 64 ==> read memory s (word i) = word 0) /\
    h <= p /\ p+n <= 2 EXP 64 ==> ht_input s (word p) (bytelist_of_num n 0)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[bytelist_of_num;ht_input;GSYM bytes_loaded;bytes_loaded_nil];ALL_TAC] THEN
  REWRITE_TAC[bytelist_of_num;HT_INPUT_CONS;GSYM WORD_ADD;READ_COMPONENT_COMPOSE;
    BYTES8_ELEMENT;READ_ELEMENT;NUM_REDUCE_CONV `0 MOD 256`;NUM_REDUCE_CONV `0 DIV 256`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HT_FLAT_ZERO_WORD = prove
 (`!h p s. (!i. h <= i /\ i < 2 EXP 64 ==> read memory s (word i) = word 0) /\
    h <= p /\ p+8 <= 2 EXP 64 ==> read (memory :> bytes64 (word p)) s = word 0`,
  REWRITE_TAC[GSYM HT_DECK_WORD;VAL_WORD_0] THEN MESON_TAC[HT_FLAT_ZERO]);;

let HT_FLAT_REGISTERS = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14. ?s.
    read RIP s = w0 /\
    read RSP s = w1 /\
    read RBX s = w2 /\
    read R12 s = w3 /\
    read R13 s = w4 /\
    read R14 s = w5 /\
    read R15 s = w6 /\
    read RBP s = w7 /\
    read RDI s = w8 /\
    read RSI s = w9 /\
    read RDX s = w10 /\
    read RCX s = w11 /\
    read R8 s = w12 /\
    read R9 s = w13 /\
    read memory s = w14`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `write RIP w0 (
    write RSP w1 (
    write RBX w2 (
    write R12 w3 (
    write R13 w4 (
    write R14 w5 (
    write R15 w6 (
    write RBP w7 (
    write RDI w8 (
    write RSI w9 (
    write RDX w10 (
    write RCX w11 (
    write R8 w12 (
    write R9 w13 (
    write memory w14 (ARB:x86state)))))))))))))))` THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]);;

let HT_FLAT_POPULATE = prove
 (`!xs lim pc r l d t f n a size ctx cfg raw avx count.
      ht_flat_sorted 0 lim xs /\ lim <= 2 EXP 64 ==>
    ?s. read RIP s = word pc /\ ht_flat_args r l d t f n s /\
        read RBX s = a /\ read R12 s = word size /\ read R13 s = ctx /\
        read RBP s = cfg /\ read R14 s = word raw /\ read R15 s = avx /\ read RSI s = word count /\
        ht_flat_placed s xs /\
        (!p. lim <= p /\ p+8 <= 2 EXP 64 ==>
          read (memory :> bytes64 (word p)) s = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_FLAT_MEMORY) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int64->byte` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`word pc:int64`;`word(r+16):int64`;`a:int64`;`word size:int64`;
    `ctx:int64`;`word raw:int64`;`avx:int64`;`cfg:int64`;`word f:int64`;`word count:int64`;
    `word l:int64`;`word d:int64`;`word t:int64`;`word n:int64`;`m:int64->byte`] HT_FLAT_REGISTERS) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:x86state` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_flat_args] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FLAT_PLACED THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_FLAT_ZERO_WORD THEN
    EXISTS_TAC `lim:num` THEN ASM_REWRITE_TAC[]]);;
