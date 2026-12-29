(* A cursor always denotes a suffix of the original file. X consumes
   its adjacent claim before the loop sees another record. *)
needs "../../proof/outer_start.ml";;

let ht_outer_suffix = new_definition
 `ht_outer_suffix a bs u input <=>
    ?pre. bs:byte list = APPEND pre input /\ u:int64 = word_add a (word(LENGTH pre))`;;

let HT_OUTER_SUFFIX = prove
 (`!a bs u input c xs more.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) ==>
    ht_outer_suffix a bs (word_add u (word(2 + LENGTH xs))) more`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_suffix;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  STRIP_TAC THEN EXISTS_TAC `APPEND pre (CONS c (APPEND xs [word 10])):byte list` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;LENGTH_APPEND;LENGTH;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let HT_OUTER_PART = prove
 (`!a bs u input areas.
    ht_outer_suffix a bs u input /\ ALL (nonoverlapping (a,LENGTH bs)) areas ==>
    ALL (nonoverlapping (u,LENGTH input)) areas`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_suffix] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LE_REFL] THEN ASM_REWRITE_TAC[GSYM LENGTH_APPEND]);;

let HT_OUTER_PAYLOAD = prove
 (`!a bs u input c xs more areas.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ALL (nonoverlapping (a,LENGTH bs)) areas ==>
    ALL (nonoverlapping (word_add u (word 1),LENGTH xs)) areas`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(input:byte list)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[HT_TAKE_RECORD;HT_TAKE_LINE]) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC]);;

let ht_outer_active = new_definition
 `ht_outer_active a bs state_ok u input st s <=>
    ht_outer_suffix a bs u input /\ state_ok u input st s`;;

let HT_OUTER_NEXT_SUFFIX = prove
 (`!a bs u input c xs more tail.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_ax_tail (val c) xs more tail ==>
    ht_outer_suffix a bs (ht_ax_cursor (val c) xs (word_add u (word(2 + LENGTH xs)))) tail`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_tail;ht_ax_cursor] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`more:byte list`;`word 116:byte`] THEN
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_ACTIVE = prove
 (`!use_sets pc stack ctx run keep goal a bs.
    ht_export_contract use_sets pc stack ctx run keep goal ==>
    ht_export_contract use_sets pc stack ctx (ht_outer_active a bs run) keep goal`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_export_contract;ht_outer_active;hoare] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "saved")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame")
       (CONJUNCTS_THEN2 (LABEL_TAC "end") (LABEL_TAC "next")))) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "saved" (fun f ->
      FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP f));
    REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "frame" (fun f ->
      FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP f)) THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    USE_THEN "end" (fun f -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
       MATCH_MP_TAC (MATCH_MP f (CONJ h k))))) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
       ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "next" (fun h -> MP_TAC (SPECL
     [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] h)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
