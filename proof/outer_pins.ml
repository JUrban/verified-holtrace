(* The descriptors are in declaration order. The proof context keeps
   newest first. Their common cursor is the length of the live context. *)
needs "../../proof/outer_inner.ml";;
needs "../../proof/core_history.ml";;

let ht_pin_text = new_definition
 `ht_pin_text ((a:int64,bs:byte list),(b:int64,ws:int16 list),(c:int64,xs:int16 list)) =
    (MAP val bs,MAP val ws,MAP val xs)`;;

let ht_pin_plan = new_definition
 `ht_pin_plan pins whole <=>
    ht_history whole /\ LENGTH pins < 2 EXP 64 /\
    MAP ht_pin_text pins = MAP ht_declaration_pin (REVERSE whole)`;;

let ht_pin_progress = new_definition
 `ht_pin_progress whole env rest <=>
    whole:(string#term)list = APPEND (REVERSE rest) env`;;

let HT_PIN_START = prove
 (`!whole. ht_pin_progress whole [] (REVERSE whole)`,
  REWRITE_TAC[ht_pin_progress;REVERSE_REVERSE;APPEND_NIL]);;

let HT_PIN_END = prove
 (`!whole env. ht_pin_progress whole env [] <=> whole = env`,
  REWRITE_TAC[ht_pin_progress;REVERSE;APPEND]);;

let HT_PIN_ADVANCE = prove
 (`!whole env d rest.
    ht_pin_progress whole env (CONS d rest) <=>
    ht_pin_progress whole (CONS d env) rest`,
  REWRITE_TAC[ht_pin_progress;REVERSE;GSYM APPEND_ASSOC;APPEND]);;

let HT_PIN_HISTORY = prove
 (`!whole env rest. ht_history whole /\ ht_pin_progress whole env rest ==> ht_history env`,
  REWRITE_TAC[ht_pin_progress] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_history whole` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC (`REVERSE(rest:(string#term)list)`,`xs:(string#term)list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;ht_history] THEN ASM_MESON_TAC[]);;

let HT_PIN_LENGTH = prove
 (`!pins whole env rest.
    ht_pin_plan pins whole /\ ht_pin_progress whole env rest ==>
    LENGTH pins = LENGTH env + LENGTH rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pin_plan;ht_pin_progress] THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o AP_TERM `LENGTH:(num list#num list#num list)list->num`) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;LENGTH_REVERSE;LENGTH_APPEND;ADD_SYM]);;

let HT_PIN_NEXT = prove
 (`!pins whole env name rhs rest.
    ht_pin_plan pins whole /\ ht_pin_progress whole env (CONS (name,rhs) rest) ==>
    LENGTH env < LENGTH pins /\ ht_intro env name rhs /\
    ht_pin_text (EL (LENGTH env) pins) = ht_declaration_pin (name,rhs)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> ASSUME_TAC(MATCH_MP HT_PIN_LENGTH h) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_pin_plan] h)) THEN
  SUBGOAL_THEN `LENGTH (env:(string#term)list) < LENGTH(pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`whole:(string#term)list`;`CONS (name,rhs) env:(string#term)list`;
      `rest:(string#term)list`] HT_PIN_HISTORY) THEN
    ASM_REWRITE_TAC[GSYM HT_PIN_ADVANCE;ht_history;FST;SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `REVERSE (whole:(string#term)list) =
    APPEND (REVERSE env) (CONS (name,rhs) rest)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_pin_progress]) THEN ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE_REVERSE];
    ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o AP_TERM `EL (LENGTH(env:(string#term)list)):
    (num list#num list#num list)list->num list#num list#num list`) THEN
  ASM_SIMP_TAC[MAP_APPEND;EL_APPEND;LENGTH_MAP;LENGTH_REVERSE;LT_REFL;SUB_REFL;MAP;EL;HD;EL_MAP]);;

let HT_PIN_LAST = prove
 (`!pins whole env name rhs rest.
    ht_pin_plan pins whole /\ ht_pin_progress whole (CONS (name,rhs) env) rest ==>
    LENGTH env < LENGTH pins /\ ht_intro env name rhs /\
    ht_pin_text (EL (LENGTH env) pins) = ht_declaration_pin (name,rhs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM HT_PIN_ADVANCE] THEN MESON_TAC[HT_PIN_NEXT]);;

let ht_pin_at = new_definition
 `ht_pin_at base i = word_add base (word(48*i)):int64`;;

let HT_PIN_CURSOR = prove
 (`!base i.
    ht_pin_at base (SUC i) = word_add (ht_pin_at base i) (word 48) /\
    word_sub (ht_pin_at base (SUC i)) (word 16) = word_add (ht_pin_at base i) (word 32)`,
  REWRITE_TAC[ht_pin_at;ARITH_RULE `48*SUC n = 48*n+48`;WORD_ADD] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_RULE);;

let ht_pin_fields = new_definition
 `ht_pin_fields pin ((a,bs),(b,ws),(c,xs)) s <=>
    read (memory :> bytes64 pin) s = a /\
    read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add pin (word 16))) s = b /\
    read (memory :> bytes64 (word_add pin (word 24))) s = word(LENGTH ws) /\
    read (memory :> bytes64 (word_add pin (word 32))) s = c /\
    read (memory :> bytes64 (word_add pin (word 40))) s = word(LENGTH xs) /\
    ht_input s a bs /\ ht_ex_words b ws s /\ ht_ex_words c xs s`;;

let ht_pin_bounds = new_definition
 `ht_pin_bounds ((a:int64,bs:byte list),(b:int64,ws:int16 list),(c:int64,xs:int16 list)) <=>
    LENGTH bs < 2 EXP 64 /\ LENGTH ws < 2 EXP 64 /\ LENGTH xs < 2 EXP 64`;;

let ht_pin_regions = new_definition
 `ht_pin_regions ((a:int64,bs:byte list),(b:int64,ws:int16 list),(c:int64,xs:int16 list)) =
    [(a,LENGTH bs);(b,2*LENGTH ws);(c,2*LENGTH xs)]`;;

let ht_pins = new_definition
 `ht_pins base pins s <=>
    !i. i < LENGTH pins ==> ht_pin_fields (ht_pin_at base i) (EL i pins) s`;;

let ht_pins_clear = new_definition
 `ht_pins_clear base pins writes <=>
    ALL (nonoverlapping (base,48*LENGTH pins)) writes /\
    (!i. i < LENGTH pins ==> ALLPAIRS nonoverlapping (ht_pin_regions (EL i pins)) writes)`;;

let HT_PIN_ROW = prove
 (`!writes:(int64#num)list. !base n i. ALL (nonoverlapping (base,48*n)) writes /\ i < n ==>
    ALL (nonoverlapping (ht_pin_at base i,48)) writes`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ht_pin_at] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC;ASM_MESON_TAC[ht_pin_at]]);;

let HT_PIN_FIELDS_KEEP = prove
 (`!pin row writes s t.
    ALL (nonoverlapping (pin,48)) writes /\ ALLPAIRS nonoverlapping (ht_pin_regions row) writes /\
    ht_protected writes s t /\ ht_pin_fields pin row s ==> ht_pin_fields pin row t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_pin_regions;ht_pin_fields;ALLPAIRS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`pin:int64`;`48`]
    HT_PROTECTED_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(fun h -> MAP_EVERY (MP_TAC o C SPEC h)
    [`0`;`8`;`16`;`24`;`32`;`40`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ARITH] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HT_PROTECTED_INPUT;HT_SG_WORDS]);;

let HT_PINS_KEEP = prove
 (`!base pins writes s t. ht_pins_clear base pins writes /\
    ht_protected writes s t /\ ht_pins base pins s ==> ht_pins base pins t`,
  REWRITE_TAC[ht_pins_clear;ht_pins] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_PIN_FIELDS_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_PIN_ROW THEN EXISTS_TAC `LENGTH(pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)` THEN
  ASM_REWRITE_TAC[]);;
