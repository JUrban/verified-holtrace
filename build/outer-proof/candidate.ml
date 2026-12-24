(* The machine checks against the private interval before increasing
   the theorem count. No syntax of the next record is needed here. *)
needs "../outer-proof/stage.ml";;

let HT_SEQUENT_EXISTS = prove
 (`!tms ids. ALL (\i. i < LENGTH tms) ids /\ ~(ids = []) ==>
    ?h p. ht_sequent_ids tms ids (h,p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sequent_ids] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `items = MAP (\i. EL (LENGTH(tms:term list) - 1 - i) tms) ids` THEN
  MAP_EVERY EXISTS_TAC [`BUTLAST (items:term list)`;`LAST (items:term list)`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC APPEND_BUTLAST_LAST THEN
  EXPAND_TAC "items" THEN ASM_REWRITE_TAC[MAP_EQ_NIL]);;

let HT_SEQUENT_UNIQUE = prove
 (`!tms ids h p k q. ht_sequent_ids tms ids (h,p) /\ ht_sequent_ids tms ids (k,q)
       ==> h = k /\ p = q`,
  REWRITE_TAC[ht_sequent_ids;GSYM HT_UNLAST] THEN MESON_TAC[option_INJ;PAIR_EQ]);;

let HT_CLAIMS_CANDIDATE = prove
 (`!tms xs cells used cap s.
    cap <= 2 EXP 61 /\
    ht_series_result (word_add cells (word(8*used)))
      (ht_series_out (LENGTH tms) cap [] xs) s /\
    ~(read RAX s = word 18446744073709551615) /\ ~(read RAX s = word 0) ==>
    ?ids h p. ht_slot_list (LENGTH tms) xs = SOME ids /\
        LENGTH ids <= cap /\ read RAX s = word(LENGTH ids) /\
        ht_interval cells used ids s /\ ht_sequent_ids tms ids (h,p) /\
        ht_read_claim tms (CONS 116 xs) = SOME(h,p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cap")
     (CONJUNCTS_THEN2 (LABEL_TAC "decoded") STRIP_ASSUME_TAC)) THEN
  USE_THEN "cap" (fun c -> USE_THEN "decoded" (fun d ->
    MP_TAC (MATCH_MP HT_SEQUENCE_RESULT (CONJ c d)))) THEN
  ASM_REWRITE_TAC[NOT_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `ids:num list`
    (CONJUNCTS_THEN2 (LABEL_TAC "slots") (LABEL_TAC "size"))) (LABEL_TAC "ok")) THEN
  USE_THEN "slots" (fun th -> USE_THEN "size" (fun sz -> USE_THEN "ok" (fun ok ->
    STRIP_ASSUME_TAC(MATCH_MP ok (CONJ th sz)))) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[HT_SLOT_LIST_INDICES] th))) THEN
  SUBGOAL_THEN `~(ids:num list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
     STRIP_ASSUME_TAC (MATCH_MP HT_SEQUENT_EXISTS (CONJ th h)))) THEN
  MAP_EVERY EXISTS_TAC [`ids:num list`;`h:term list`;`p:term`] THEN
  ASM_REWRITE_TAC[ht_interval] THEN ASM_MESON_TAC[HT_IDS_CLAIM]);;

let HT_REVERSE_INDEX = prove
 (`!l:A list. !i. i < LENGTH l ==> EL (LENGTH l - 1 - i) (REVERSE l) = EL i l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;REVERSE;LT_0;LT_SUC;ARITH_RULE `~(i < 0)`] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL;HD;TL;EL_APPEND;LENGTH_REVERSE;
    ARITH_RULE `SUC n - 1 - 0 = n`;LT_REFL;SUB_REFL;LT_SUC;
    ARITH_RULE `SUC n - 1 - SUC i = n - 1 - i`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(t:A list) - 1 - i < LENGTH t` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[]]);;

let HT_INTERVAL_GET = prove
 (`!cells start ids s i. ht_interval cells start ids s /\ i < LENGTH ids ==>
   read (memory :> bytes64 (word_add cells (word(8*(start+i))))) s = word(EL i ids)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_interval;ht_arena;LENGTH_REVERSE;LENGTH_MAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `LENGTH(ids:num list) - 1 - i`) ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(ids:num list) - 1 - i < LENGTH ids /\
                LENGTH ids - 1 - (LENGTH ids - 1 - i) = i` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[LENGTH_MAP]
    (ISPEC `MAP word ids:int64 list` HT_REVERSE_INDEX);EL_MAP;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;LEFT_ADD_DISTRIB]);;

let HT_SEQUENT_GET = prove
 (`!tms ids h p i. ht_sequent_ids tms ids (h,p) /\ i <= LENGTH h ==>
    ht_slot tms (EL i ids) (if i < LENGTH h then EL i h else p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC (MATCH_MP HT_IDS_LENGTH th) THEN
               MP_TAC(REWRITE_RULE[ht_sequent_ids;GSYM ALL_EL] th)) ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`)
    (MP_TAC o AP_TERM `EL i:term list->term`)) THEN
  SUBGOAL_THEN `i < LENGTH(ids:num list)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP;EL_APPEND;ht_slot] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i - LENGTH(h:term list) = 0` SUBST1_TAC THENL
   [ASM_ARITH_TAC;SIMP_TAC[EL;HD]]);;

let ht_claim_word = new_definition
 `ht_claim_word cells slots j s =
    read (memory :> bytes64
       (word_add slots (word(8 * val(read (memory :> bytes64
          (word_add cells (word(8*j)))) s))))) s`;;

let HT_INTERVAL_TERM = prove
 (`!cells slots start ids s i tms h p types nodes ws.
    ht_interval cells start ids s /\ ht_sequent_ids tms ids (h,p) /\
    i <= LENGTH h /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s ==>
    ht_reference types nodes (if i < LENGTH h then EL i h else p)
                 (ht_claim_word cells slots (start+i) s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "interval")
   (CONJUNCTS_THEN2 (LABEL_TAC "ids") (CONJUNCTS_THEN2 (LABEL_TAC "index")
      STRIP_ASSUME_TAC))) THEN
  USE_THEN "ids" (fun ids -> USE_THEN "index" (fun index ->
    let slot = MATCH_MP HT_SEQUENT_GET (CONJ ids index) in
    ASSUME_TAC(MATCH_MP HT_IDS_LENGTH ids) THEN ASSUME_TAC slot THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_slot] slot)))) THEN
  SUBGOAL_THEN `i < LENGTH(ids:num list) /\ EL i ids < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_claim_word;HT_INTERVAL_GET;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  MATCH_MP_TAC HT_SLOT_READ THEN
  MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN ASM_REWRITE_TAC[]);;

let HT_ARCHIVE_LOOKUP = prove
 (`!cells ends used tms db s slots types nodes ws i h p.
    ht_archive cells ends used tms db s /\ used < 2 EXP 64 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ ht_slot db i (h,p) ==>
    ?start. ht_boundary ends i s = word start /\
      ht_boundary ends (SUC i) s = word(start + LENGTH h + 1) /\
      start + LENGTH h < used /\
      ht_reference types nodes p (ht_claim_word cells slots (start + LENGTH h) s) /\
      (!j. j < LENGTH h ==> ht_reference types nodes (EL j h)
          (ht_claim_word cells slots (start+j) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_archive] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "archive"))
    STRIP_ASSUME_TAC) THEN
  USE_THEN "archive" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_IDS_LENGTH) THEN
  EXISTS_TAC `start:num` THEN
  SUBGOAL_THEN `!j. j <= LENGTH h ==>
       ht_reference types nodes (if j < LENGTH h then EL j h else p)
          (ht_claim_word cells slots (start+j) s)` (LABEL_TAC "word") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_INTERVAL_TERM THEN
    MAP_EVERY EXISTS_TAC [`ids:num list`;`tms:term list`;`ws:int64 list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `m + SUC n = m + n + 1`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN CONJ_TAC THENL
   [USE_THEN "word" (MP_TAC o SPEC `LENGTH(h:term list)`) THEN REWRITE_TAC[LE_REFL;LT_REFL];
    GEN_TAC THEN DISCH_TAC THEN REMOVE_THEN "word" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[LT_IMP_LE]]);;

let HT_ARCHIVE_END = prove
 (`!cells ends used tms db s slots types nodes ws.
    ht_archive cells ends used tms db s /\ used < 2 EXP 64 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ ~(LENGTH db = 0) /\
    ht_boundary ends (LENGTH db) s =
      word_add (ht_boundary ends (LENGTH db - 1) s) (word 1) ==>
    ?p. ht_lookup db 0 = SOME([],p) /\
        ht_reference types nodes p (ht_claim_word cells slots (used-1) s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "archive") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `EL 0 (db:(term list#term)list)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:term list` (X_CHOOSE_THEN `p:term` ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_slot (db:(term list#term)list) (LENGTH db - 1) (h,p)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_slot;SUB_REFL] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
    `db:(term list#term)list`;`s:x86state`;`slots:int64`;
    `types:num->type->bool`;`nodes:num->term->bool`;`ws:int64 list`;`LENGTH(db:(term list#term)list) - 1`;
    `h:term list`;`p:term`] HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `SUC (LENGTH (db:(term list#term)list) - 1) = LENGTH db` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `used = start + 1 /\ start + LENGTH (h:term list) + 1 = start + 1`
    STRIP_ASSUME_TAC THENL
   [USE_THEN "archive" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive]) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
    SUBGOAL_THEN `word (start + 1):int64 = word(start + LENGTH (h:term list) + 1)`
      MP_TAC THENL [ASM_MESON_TAC[WORD_ADD];ALL_TAC] THEN
    SUBGOAL_THEN `start + LENGTH(h:term list) + 1 < 2 EXP 64 /\ start + 1 < 2 EXP 64`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `h:term list = []` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  EXISTS_TAC `p:term` THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH;ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[HT_LOOKUP;ht_get;ARITH_RULE `(n+1)-1 = n`] THEN ASM_ARITH_TAC);;
