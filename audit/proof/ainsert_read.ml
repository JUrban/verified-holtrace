(* The installation copies exactly the first three descriptors and
   keeps their input ranges, without keeping any scratch pointers. *)
needs "../../proof/ainsert_code.ml";;
needs "../../proof/bijection_store.ml";;

let ht_aw_slices = new_definition
 `ht_aw_slices n absn repn a b c xs ys zs s <=>
    LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 /\ LENGTH zs < 2 EXP 64 /\
    ht_symbol (MAP val xs) = SOME n /\ ht_symbol (MAP val ys) = SOME absn /\
    ht_symbol (MAP val zs) = SOME repn /\ ht_input s a xs /\ ht_input s b ys /\ ht_input s c zs`;;

let ht_aw_names = new_definition
 `ht_aw_names a b c (xs:byte list) (ys:byte list) (zs:byte list) =
    [(a:int64,LENGTH xs);(b:int64,LENGTH ys);(c:int64,LENGTH zs)]`;;

let HT_AW_DECODE = prove
 (`!n absn repn vs a raw buf s. LENGTH raw < 2 EXP 64 /\
    ht_ds_rows a raw (ht_aj_fields n absn repn vs) buf s ==>
    ?b c xs ys zs. ht_aw_slices n absn repn a b c xs ys zs s /\
      ht_aw_fields buf a (word(LENGTH xs)) b (word(LENGTH ys)) c (word(LENGTH zs)) s /\
      (!ws. ALL (nonoverlapping (a,LENGTH raw)) ws ==>
            ALLPAIRS nonoverlapping (ht_aw_names a b c xs ys zs) ws)`,
  REWRITE_TAC[ht_aj_fields;ht_ds_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`word_add a (word(SUC(LENGTH(bs:byte list)))):int64`;
    `word_add (word_add a (word(SUC(LENGTH(bs:byte list))))) (word(SUC(LENGTH(bs':byte list)))):int64`;
    `bs:byte list`;`bs':byte list`;`bs'':byte list`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `16 + 8 = 24`;
    ARITH_RULE `16 + 16 = 32`;ARITH_RULE `16 + 24 = 40`;ARITH_RULE `16 + 32 = 48`]) THEN
  REWRITE_TAC[ht_aw_slices;ht_aw_fields;ht_aw_names;ALLPAIRS] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  UNDISCH_TAC `LENGTH(raw:byte list) < 2 EXP 64` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC (SPECL [`ws:(int64#num)list`;`a:int64`;`LENGTH(raw:byte list)`;`0`;
      `LENGTH(bs:byte list)`] HT_FRAME_SUBRANGE) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `LENGTH(raw:byte list)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC;
    MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `LENGTH(raw:byte list)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC]);;

let HT_AW_SLICES_KEEP = prove
 (`!ws n absn repn a b c xs ys zs s t.
    ht_aw_slices n absn repn a b c xs ys zs s /\ ht_protected ws s t /\
    ALLPAIRS nonoverlapping (ht_aw_names a b c xs ys zs) ws ==>
    ht_aw_slices n absn repn a b c xs ys zs t`,
  REWRITE_TAC[ht_aw_names;ht_aw_slices;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_AW_PINS = prove
 (`!pin f g rest s. ht_pins pin (CONS f (CONS g rest)) s ==>
    ht_pins (word_add pin (word 96)) rest s`,
  REWRITE_TAC[ht_pins;LENGTH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `SUC(SUC i)`) THEN
  ASM_REWRITE_TAC[EL;TL;LT_SUC;ht_pin_at;ARITH_RULE `48*SUC(SUC i) = 96 + 48*i`;
                  WORD_ADD;WORD_ADD_ASSOC]);;
