(* The t payload is an interval of absolute term slots in wire order.
   The final slot is always the conclusion. *)
needs "../outer-proof/positions.ml";;
needs "../../proof/direct.ml";;
needs "../../proof/set_stream.ml";;

let ht_sequent_ids = new_definition
 `ht_sequent_ids (tms:term list) ids (h,p) <=>
     ALL (\i. i < LENGTH tms) ids /\
     MAP (\i. EL (LENGTH tms - 1 - i) tms) ids = APPEND h [p]`;;

let HT_IDS_CLAIM = prove
 (`!tms xs ids h p. ht_slot_list (LENGTH tms) xs = SOME ids ==>
     (ht_sequent_ids tms ids (h,p) <=> ht_read_claim tms (CONS 116 xs) = SOME(h,p))`,
  REWRITE_TAC[ht_sequent_ids;HT_READ_CLAIM;HT_CLAIM_SLOTS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    REWRITE_TAC[th;CONJUNCT1(REWRITE_RULE[HT_SLOT_LIST_INDICES] th);
                option_INJ;UNWIND_THM1;UNWIND_THM2]));;

let HT_IDS_LENGTH = prove
 (`!tms ids h p. ht_sequent_ids tms ids (h,p) ==> LENGTH ids = SUC (LENGTH h)`,
  REWRITE_TAC[ht_sequent_ids] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o AP_TERM `LENGTH:term list->num`) THEN
  REWRITE_TAC[LENGTH_MAP;LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let HT_IDS_EXTEND = prove
 (`!tms ids hp t. ht_sequent_ids tms ids hp ==> ht_sequent_ids (CONS t tms) ids hp`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sequent_ids;LENGTH] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[GSYM ALL_MEM;LT_SUC_LE;LT_IMP_LE];ALL_TAC] THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < LENGTH (tms:term list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GSYM ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `SUC (LENGTH(tms:term list)) - 1 - x = SUC (LENGTH tms - 1 - x)` SUBST1_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[EL;TL]]);;

let HT_DIRECT_CLAIM = prove
 (`!tys tms db ns r xs ids h p.
     ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p) /\
     ht_direct r db h p ==>
     ht_set_advance (CONS 116 xs) (tys,tms,db,ns,SOME r) =
         SOME(tys,tms,CONS (h,p) db,ns,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DIRECT;ht_set_advance;ht_kind;HD;ARITH_EQ;ht_bind] THEN
  STRIP_TAC THEN SUBGOAL_THEN `ht_read_claim tms (CONS 116 xs) = SOME(h,p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_IDS_CLAIM];ASM_REWRITE_TAC[ht_bind]]);;

let ht_boundary = new_definition
 `ht_boundary ends i s = read (memory :> bytes64 (word_add ends (word(8*i)))) s`;;

let ht_interval = new_definition
 `ht_interval cells start ids s <=>
     ht_arena (word_add cells (word(8*start))) (REVERSE (MAP word ids)) s`;;

let ht_archive = new_definition
 `ht_archive cells ends used tms db s <=>
    ht_boundary ends (LENGTH db) s = word used /\
    !i hp. ht_slot db i hp ==>
      ?start ids. start + LENGTH ids <= used /\
        ht_boundary ends i s = word start /\
        ht_boundary ends (SUC i) s = word(start + LENGTH ids) /\
        ht_interval cells start ids s /\ ht_sequent_ids tms ids hp`;;

let HT_ARCHIVE_EMPTY = prove
 (`!cells ends tms s.
    ht_archive cells ends 0 tms [] s <=>
    read (memory :> bytes64 ends) s = word 0`,
  REWRITE_TAC[ht_archive;ht_boundary;ht_slot;LENGTH;MULT_CLAUSES;WORD_ADD_0;LT]);;

let HT_ARCHIVE_EXTEND = prove
 (`!cells ends used tms db s t. ht_archive cells ends used tms db s
     ==> ht_archive cells ends used (CONS t tms) db s`,
  REWRITE_TAC[ht_archive] THEN MESON_TAC[HT_IDS_EXTEND]);;

let HT_SLOT_CONS = prove
 (`!xs:A list. !x i y. ht_slot (CONS x xs) i y <=>
     (i = LENGTH xs /\ y = x) \/ ht_slot xs i y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ht_slot;LENGTH] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = LENGTH (xs:A list)` THENL
     [UNDISCH_TAC `EL (SUC(LENGTH xs) - 1 - i) (CONS (x:A) xs) = y` THEN
      ASM_REWRITE_TAC[ARITH_RULE `SUC n - 1 - n = 0`;EL;HD] THEN MESON_TAC[];
      DISJ2_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `SUC(LENGTH(xs:A list)) - 1 - i = SUC(LENGTH xs - 1 - i)` ASSUME_TAC THENL
       [ASM_ARITH_TAC;ASM_MESON_TAC[EL;TL]]];
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[ht_slot;LENGTH;ARITH_RULE `SUC n - 1 - n = 0`;EL;HD;LT];
      ASM_MESON_TAC[HT_SLOT_EXTEND]]]);;

let HT_ARCHIVE_PUBLISH = prove
 (`!cells ends used tms db s ids hp.
    ht_archive cells ends used tms db s /\ ht_sequent_ids tms ids hp /\
    ht_interval cells used ids s /\
    ht_boundary ends (SUC (LENGTH db)) s = word(used + LENGTH ids)
    ==> ht_archive cells ends (used + LENGTH ids) tms (CONS hp db) s`,
  REWRITE_TAC[ht_archive;HT_SLOT_CONS;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`used:num`;`ids:num list`] THEN ASM_REWRITE_TAC[LE_REFL];
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MAP_EVERY EXISTS_TAC [`start:num`;`ids':num list`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let HT_INTERVAL_KEEP = prove
 (`!cells start ids used s t.
    ht_same_words (cells,8*used) s t /\ start + LENGTH ids <= used /\
    ht_interval cells start ids s ==> ht_interval cells start ids t`,
  REWRITE_TAC[ht_interval;ht_same_words;ht_arena;LENGTH_REVERSE;LENGTH_MAP;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "keep" (MP_TAC o SPEC `8*start + 8*(LENGTH(ids:num list) - 1 - i)`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[]]);;

let HT_ARCHIVE_KEEP = prove
 (`!cells ends used tms db s t. ht_archive cells ends used tms db s /\
    ht_same_words (cells,8*used) s t /\
    ht_same_words (ends,8*SUC(LENGTH db)) s t ==>
    ht_archive cells ends used tms db t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_archive] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "archive"))
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ends" o REWRITE_RULE[ht_same_words]))) THEN
  SUBGOAL_THEN `!j. j <= LENGTH(db:(term list#term)list) ==>
                ht_boundary ends j t = ht_boundary ends j s` (LABEL_TAC "boundary") THENL
   [REWRITE_TAC[ht_boundary] THEN REPEAT STRIP_TAC THEN USE_THEN "ends" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LE_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun slot ->
    ASSUME_TAC (CONJUNCT1 (REWRITE_RULE[ht_slot] slot)) THEN
    USE_THEN "archive" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th slot))) THEN
  MAP_EVERY EXISTS_TAC [`start:num`;`ids:num list`] THEN
  ASM_SIMP_TAC[LT_IMP_LE;ARITH_RULE `i < n ==> SUC i <= n`] THEN
  MATCH_MP_TAC HT_INTERVAL_KEEP THEN MAP_EVERY EXISTS_TAC [`used:num`;`s:x86state`] THEN
  ASM_REWRITE_TAC[]);;
