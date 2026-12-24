(* Symbols are interned from right to left. A nonempty suffix uses
   the pair (tail ID, head octet). Zero is the empty tail only. *)
needs "../../proof/typegraph.ml";;

let ht_suffix = new_definition
 `ht_suffix names i (s:string) <=>
     (i = 0 /\ s = "") \/ (~(i = 0) /\ ~(s = "") /\ names i s)`;;

let ht_symbol_key = new_definition
 `ht_symbol_key i b:int64 = word(256*i + b)`;;

let ht_namekey = new_definition
 `ht_namekey names k s <=>
    ?c cs i. s = CONS c cs /\ ht_suffix names i cs /\ i < 2 EXP 31 /\
             k = ht_symbol_key i (ht_ascii c)`;;

let HT_ASCII_BOUND = prove
 (`!c. ht_ascii c < 256`,
  MATCH_MP_TAC char_INDUCT THEN REWRITE_TAC[FORALL_BOOL_THM;ht_ascii] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_ASCII_CHAR = prove
 (`!n. n < 256 ==> ht_ascii(ht_char n) = n`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[ht_char] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_OCTET_TEXT = prove
 (`!bs:byte list. ht_text (MAP ht_char (MAP val bs)) = MAP val bs`,
  REWRITE_TAC[ht_text] THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[MAP;HT_ASCII_CHAR;CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_8] (ISPEC `x:byte` VAL_BOUND))]);;

let HT_SYMBOL_BYTES = prove
 (`!bs:byte list. ht_symbol (MAP val bs) =
     if bs = [] then NONE else SOME (MAP ht_char (MAP val bs))`,
  GEN_TAC THEN REWRITE_TAC[ht_symbol;LET_DEF;LET_END_DEF;HT_OCTET_TEXT] THEN
  STRUCT_CASES_TAC (ISPEC `bs:byte list` list_CASES) THEN
  REWRITE_TAC[MAP;NOT_CONS_NIL]);;

let HT_SYMBOL_KEY_INJ = prove
 (`!i j c d. i < 2 EXP 31 /\ j < 2 EXP 31 /\
    ht_symbol_key i (ht_ascii c) = ht_symbol_key j (ht_ascii d) ==>
    i = j /\ c = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_symbol_key;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  MP_TAC(SPEC `c:char` HT_ASCII_BOUND) THEN MP_TAC(SPEC `d:char` HT_ASCII_BOUND) THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `256*i + ht_ascii c = 256*j + ht_ascii d` MP_TAC THENL
   [ASM_MESON_TAC[MOD_LT;ARITH_RULE `!a i. i < 2 EXP 31 /\ a < 256
                                 ==> 256*i+a < 2 EXP 64`];
    DISCH_TAC THEN SUBGOAL_THEN `i:num = j` ASSUME_TAC THENL
     [ASM_CASES_TAC `i:num = j` THEN ASM_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ht_ascii c = ht_ascii d` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_MESON_TAC[HT_CHAR]]]);;

let HT_SUFFIX_CODES = prove
 (`!names. ht_codes names ==> ht_codes (ht_suffix names)`,
  REWRITE_TAC[ht_codes;ht_suffix] THEN MESON_TAC[]);;

let HT_NAME_CODEC = prove
 (`ht_codec ht_namekey`,
  REWRITE_TAC[ht_codec;ht_namekey] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `i:num = i' /\ c:char = c'` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_SYMBOL_KEY_INJ];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_codes] o MATCH_MP HT_SUFFIX_CODES) THEN ASM_MESON_TAC[];
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_codes] o MATCH_MP HT_SUFFIX_CODES) THEN ASM_MESON_TAC[CONS_11];
    MAP_EVERY EXISTS_TAC [`c:char`;`cs:string`;`i:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_suffix]]);;

let HT_NAME_STEP = prove
 (`!names ks id s b:byte.
    ht_graph ht_namekey names ks /\ ht_suffix names id s /\ LENGTH ks < 2 EXP 31 ==>
    ht_namekey names (ht_symbol_key id (val b)) (CONS (ht_char (val b)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_namekey] THEN
  MAP_EVERY EXISTS_TAC [`ht_char(val(b:byte))`;`s:string`;`id:num`] THEN
  SUBGOAL_THEN `val(b:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
    ASM_SIMP_TAC[HT_ASCII_CHAR]] THEN
  UNDISCH_TAC `ht_suffix names id (s:string)` THEN REWRITE_TAC[ht_suffix] THEN STRIP_TAC THENL
   [ASM_ARITH_TAC;ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS]]);;

let HT_NAME_INTERN = prove
 (`!names ks id s b cap ks' j.
    ht_graph ht_namekey names ks /\ ht_suffix names id s /\ LENGTH ks <= cap /\
    cap < 2 EXP 31 /\
    ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val b)) = SOME(ks',j) ==>
    ?names'. ht_graph ht_namekey names' ks' /\
      ht_suffix names' j (CONS (ht_char (val (b:byte))) s) /\
      LENGTH ks' <= cap /\ (!i x. names i x ==> names' i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ht_namekey`;`names:num->string->bool`;`ks:int64 list`;`ht_hash cap:int64->num`;
    `cap:num`;`ht_symbol_key id (val (b:byte))`;`CONS (ht_char (val (b:byte))) s`;
    `ks':int64 list`;`j:num`] HT_GRAPH_INTERN) THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[HT_NAME_CODEC] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HT_NAME_STEP THEN EXISTS_TAC `ks:int64 list` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  EXISTS_TAC `nodes':num->string->bool` THEN ASM_REWRITE_TAC[ht_suffix;NOT_CONS_NIL] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LT_REFL];
    MP_TAC(SPECL [`ht_hash cap:int64->num`;`cap:num`;`ks:int64 list`;`ht_symbol_key id (val (b:byte))`;
                 `ks':int64 list`;`j:num`] HT_INTERN) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_graph]]);;

let ht_name_fold = new_recursive_definition list_RECURSION
 `(ht_name_fold [] cap ks id = SOME(ks,id)) /\
  (ht_name_fold (CONS (b:byte) rest) cap ks id =
      ht_bind (ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val b)))
       (\p. ht_name_fold rest cap (FST p) (SND p)))`;;

let HT_NAME_FOLD = prove
 (`!bs names ks id s cap ks' j.
    ht_graph ht_namekey names ks /\ ht_suffix names id s /\ LENGTH ks <= cap /\
    cap < 2 EXP 31 /\ ht_name_fold bs cap ks id = SOME(ks',j) ==>
    ?names'. ht_graph ht_namekey names' ks' /\
      ht_suffix names' j (APPEND (MAP ht_char (MAP val (REVERSE bs))) s) /\
      LENGTH ks' <= cap /\ (!i x. names i x ==> names' i x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_name_fold;REVERSE;MAP;APPEND;option_INJ;PAIR_EQ;
    HT_BIND;EXISTS_PAIR_THM;MAP_APPEND;GSYM APPEND_ASSOC] THENL
   [MESON_TAC[];REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`ks:int64 list`;`id:num`;`s:string`;`h:byte`;
    `cap:num`;`p1:int64 list`;`p2:num`] HT_NAME_INTERN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `mid:num->string->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`mid:num->string->bool`;`p1:int64 list`;`p2:num`;
      `CONS (ht_char(val(h:byte))) s`;`cap:num`;`ks':int64 list`;`j:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `names':num->string->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_NAME_RESOLVE = prove
 (`!bs names ks cap ks' j.
    ~(bs = []) /\ ht_graph ht_namekey names ks /\ LENGTH ks <= cap /\
    cap < 2 EXP 31 /\ ht_name_fold (REVERSE bs) cap ks 0 = SOME(ks',j) ==>
    ?names' text. ht_graph ht_namekey names' ks' /\ names' j text /\
      ht_symbol (MAP val bs) = SOME text /\
      LENGTH ks' <= cap /\ (!i x. names i x ==> names' i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`REVERSE(bs:byte list)`;`names:num->string->bool`;`ks:int64 list`;
        `0`;`"":string`;`cap:num`;`ks':int64 list`;`j:num`] HT_NAME_FOLD) THEN
  ASM_REWRITE_TAC[REVERSE_REVERSE;APPEND_NIL;ht_suffix;HT_SYMBOL_BYTES] THEN
  MP_TAC(ISPEC `bs:byte list` list_CASES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAP;NOT_CONS_NIL] THEN ASM_MESON_TAC[]);;
