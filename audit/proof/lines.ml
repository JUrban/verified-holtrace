(* A total parser for the HOLTrace 1 header and printable LF-terminated
   records. An empty body is a valid frame but cannot establish a goal. *)
needs "../proof/native.ml";;
needs "../proof/read.ml";;

let ht_flat = new_definition
 `ht_flat lines = ITLIST (\l acc. APPEND l (CONS 10 acc)) lines []`;;

let ht_print = new_definition
 `ht_print c <=> 32 <= c /\ c <= 126`;;

let ht_push = new_definition
 `ht_push c lines =
   if c = 10 then SOME(CONS [] lines)
   else if ht_print c /\ ~(lines = []) then
          SOME(CONS (CONS c (HD lines)) (TL lines))
        else NONE`;;

let ht_lines = new_recursive_definition list_RECURSION
 `(ht_lines [] = SOME []) /\
  (ht_lines (CONS c bs) = ht_bind (ht_lines bs) (ht_push c))`;;

let HT_PUSH = prove
 (`!c lines ls. ht_push c lines = SOME ls /\ ALL (ALL ht_print) lines ==>
     ALL (ALL ht_print) ls /\ ht_flat ls = CONS c (ht_flat lines)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[ht_push;NOT_CONS_NIL;HD;TL;ALL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;MESON[option_INJ] `SOME x = SOME y <=> y = x`]) THEN
  REWRITE_TAC[ht_flat;ITLIST] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL;APPEND;ITLIST]);;

let HT_LINES_SOUND = prove
 (`!bs lines. ht_lines bs = SOME lines ==>
              ALL (ALL ht_print) lines /\ ht_flat lines = bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_lines;HT_BIND;option_INJ] THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL;ht_flat;ITLIST];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_PUSH]]);;

let HT_LINE_APPEND = prove
 (`!line rest lines. ALL ht_print line /\ ht_lines rest = SOME lines ==>
    ht_lines (APPEND line (CONS 10 rest)) = SOME(CONS line lines)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;APPEND] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ht_lines;ht_bind;ht_push];
    FIRST_X_ASSUM (MP_TAC o SPECL [`rest:num list`;`lines:(num list)list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(h = 10)` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_print h` THEN REWRITE_TAC[ht_print] THEN ARITH_TAC;
      ONCE_REWRITE_TAC[ht_lines] THEN
      ASM_REWRITE_TAC[ht_bind;ht_push;NOT_CONS_NIL;HD;TL]]]);;

let HT_LINES_COMPLETE = prove
 (`!lines. ALL (ALL ht_print) lines ==> ht_lines (ht_flat lines) = SOME lines`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ht_flat;ITLIST;ht_lines] THEN
  STRIP_TAC THEN MATCH_MP_TAC HT_LINE_APPEND THEN ASM_MESON_TAC[ht_flat]);;


let ht_read_lines = new_definition
 `ht_read_lines bs =
    ht_bind (ht_lines bs)
      (\ls. if ~(ls = []) /\ HD ls = ht_text "HOLTrace 1"
            then SOME(TL ls) else NONE)`;;

let HT_HEADER_OK = prove
 (`ALL ht_print (ht_text "HOLTrace 1")`,
  REWRITE_TAC[ht_text;ht_ascii;MAP;ALL;ht_print] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_HEADER_LINES = prove
 (`!bs lines. ht_read_lines bs = SOME lines <=>
              ht_lines bs = SOME(CONS (ht_text "HOLTrace 1") lines)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_lines;HT_BIND] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `ls:(num list)list` MP_TAC) THEN
    STRUCT_CASES_TAC(ISPEC `ls:(num list)list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL;option_DISTINCT;HD;TL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `CONS (ht_text "HOLTrace 1") lines` THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL;HD;TL]]);;

let HT_FRAME = prove
 (`!bs lines. ht_read_lines bs = SOME lines <=>
    bs = ht_octets lines /\ ALL (ALL (\c. 32 <= c /\ c <= 126)) lines`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_HEADER_LINES] THEN
  MP_TAC(SPEC `CONS (ht_text "HOLTrace 1") lines` HT_LINES_COMPLETE) THEN
  MP_TAC(SPECL [`bs:num list`;`CONS (ht_text "HOLTrace 1") lines`] HT_LINES_SOUND) THEN
  REWRITE_TAC[ht_flat;ht_octets;ITLIST;ALL;HT_HEADER_OK;ETA_AX;GSYM ht_print] THEN
  MESON_TAC[]);;

let HT_PURE_FRAME = prove
 (`!bs h p. ht_pure bs h p <=>
    ?lines ins. ht_read_lines bs = SOME lines /\
                ht_parse lines [] [] 0 [] NONE ins /\ ht_run ins [] (h,p)`,
  REWRITE_TAC[ht_pure;HT_FRAME;CONJ_ASSOC]);;

let HT_LINES_UNIQUE = prove
 (`!bs x y. ht_read_lines bs = SOME x /\ ht_read_lines bs = SOME y ==> x = y`,
  MESON_TAC[option_INJ]);;
