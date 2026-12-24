(* A successful read of the original proof accounts for every installed
   symbol. Only the original proof contributes rows. The appendix cannot
   install definitions. *)
needs "../../proof/echo_prefix.ml";;
needs "../../proof/sheet_test.ml";;

let ht_sheet_row = new_definition
 `ht_sheet_row l <=> ~(l = []) /\ (HD l = 65 \/ HD l = 67)`;;

let HT_SHEET_TAIL = prove
 (`!l xs. ALL ht_print l ==>
    ht_sheet I 1 (APPEND l (CONS 10 xs)) = APPEND l (CONS 10 (ht_sheet I 2 xs)) /\
    ht_sheet I 0 (APPEND l (CONS 10 xs)) = ht_sheet I 2 xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;APPEND;ht_sheet;I_THM;LET_DEF;LET_END_DEF;
     ht_sheet_next;ht_sheet_take;ARITH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 10)` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_print h` THEN REWRITE_TAC[ht_print] THEN ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let HT_SHEET_ROW = prove
 (`!l xs. ALL ht_print l ==>
    ht_sheet I 2 (APPEND l (CONS 10 xs)) =
      if ht_sheet_row l then APPEND l (CONS 10 (ht_sheet I 2 xs))
      else ht_sheet I 2 xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;APPEND;ht_sheet;I_THM;LET_DEF;LET_END_DEF;
     ht_sheet_next;ht_sheet_take;ht_sheet_row;NOT_CONS_NIL;HD;ARITH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 10)` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_print h` THEN REWRITE_TAC[ht_print] THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[HT_SHEET_TAIL]]);;

let HT_SHEET_FLAT = prove
 (`!ls. ALL (ALL ht_print) ls ==>
    ht_lines (ht_sheet I 2 (ht_flat ls)) = SOME(FILTER ht_sheet_row ls)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ht_flat;ITLIST;ht_sheet;ht_lines;FILTER] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_SHEET_ROW] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_flat]) THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC HT_LINE_APPEND THEN ASM_SIMP_TAC[]);;

let HT_SHEET_LINES = prove
 (`!bs ls. ht_read_lines bs = SOME ls ==>
    ht_lines (ht_sheet I 2 bs) = SOME(FILTER ht_sheet_row ls)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_HEADER_LINES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_LINES_SOUND) THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP HT_SHEET_FLAT h)) THEN
  ASM_REWRITE_TAC[FILTER] THEN
  REWRITE_TAC[ht_sheet_row;ht_text;ht_ascii;MAP;HD;ARITH]);;

let ht_sheet_seen = new_definition
 `ht_sheet_seen ns d <=>
    (!n. MEM n (MAP FST (ht_schemes d)) ==> MEM n (FST ns)) /\
    (!n. MEM n (MAP FST (ht_tyops d)) ==> MEM n (SND ns))`;;

let HT_SHEET_SKIP = prove
 (`!n xs i ys. ht_read_index n xs = SOME(i,ys) ==> ht_sheet_skip xs = SOME ys`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `xs:num list = []` THEN
  ASM_REWRITE_TAC[ht_read_index;ht_sheet_skip;option_DISTINCT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ;
     HT_ADJUST_NEG;HT_ADJUST_POS]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind;SND]);;

let HT_SHEET_MORE = prove
 (`!l ns ms d. ht_sheet_add l ns = SOME ms /\ ht_sheet_seen ns d ==>
    ht_sheet_seen ms d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sheet_add;HT_BIND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:num list` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) ASSUME_TAC) THEN
  COND_CASES_TAC THEN REWRITE_TAC[HT_BIND;option_INJ] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (SUBST1_TAC o SYM o check (fun h -> rhs(concl h) = `ms:string list#string list`)) THEN
  UNDISCH_TAC `ht_sheet_seen ns d` THEN REWRITE_TAC[ht_sheet_seen;FST;SND;MEM] THEN MESON_TAC[]);;

let HT_SHEET_CONSTANT = prove
 (`!l ns ms tms d. HD l = 67 /\ ht_full_define tms (TL l) = SOME d /\
      ht_sheet_add l ns = SOME ms ==> ht_sheet_seen ms d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_define;ht_symbol;LET_DEF;LET_END_DEF;
     HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SHEET_SKIP) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_sheet_add]) THEN
  ASM_REWRITE_TAC[ht_bind;option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM (SUBST1_TAC o SYM o check (fun h -> rhs(concl h) = `d:ht_entry`)) THEN
  REWRITE_TAC[ht_sheet_seen;ht_schemes;ht_tyops;MAP;MEM;FST;SND] THEN MESON_TAC[]);;

let HT_SHEET_SUBSET = prove
 (`!l ns ms ds tys tms k q. HD l = 65 /\
      ht_full_subset ds tys tms k (TL l) = SOME q /\
      ht_sheet_add l ns = SOME ms ==> ht_sheet_seen ms (FST q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_subset;LET_DEF;LET_END_DEF;
     HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  STRIP_TAC THEN EVERY_ASSUM (fun h -> try ASSUME_TAC (MATCH_MP HT_SHEET_SKIP h) with Failure _ -> ALL_TAC) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_sheet_add]) THEN
  ASM_REWRITE_TAC[ht_bind;option_INJ;ARITH] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM (SUBST1_TAC o SYM o check (fun h -> rhs(concl h) = `q:ht_entry#num`)) THEN
  REWRITE_TAC[ht_sheet_seen;ht_schemes;ht_tyops;MAP;MEM;FST;SND] THEN MESON_TAC[]);;

let HT_SHEET_RECORD = prove
 (`!l policy st. !u d. ht_full_record policy l st = SOME u /\ MEM d (FST u) ==>
      MEM d (FST st) \/
      ht_sheet_row l /\ (!ns ms. ht_sheet_add l ns = SOME ms ==> ht_sheet_seen ms d)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`,
       `st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;FST;ht_full_record;ht_sheet_row] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;option_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM (SUBST1_TAC o SYM o check (fun h -> is_var(rhs(concl h)) && is_pair(lhs(concl h)))) THEN
  REWRITE_TAC[FST;MEM] THEN TRY (CONV_TAC TAUT THEN NO_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SHEET_CONSTANT;HT_SHEET_SUBSET]);;

let HT_SHEET_RUN = prove
 (`!ls policy st u d ns.
    ht_echo_run policy ls st = SOME u /\ MEM d (FST u) /\
    ht_sheet_names (FILTER ht_sheet_row ls) = SOME ns ==>
    MEM d (FST st) \/ ht_sheet_seen ns d`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_echo_run;option_INJ] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_run;FILTER;HT_BIND] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ht_sheet_names;HT_BIND] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      FIRST_ASSUM (fun j -> MP_TAC (MATCH_MP th (CONJ h (CONJ i j))))))) THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
        MP_TAC (MATCH_MP HT_SHEET_RECORD (CONJ th h)))) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[HT_SHEET_MORE];
      FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
        MP_TAC (MATCH_MP HT_SHEET_RECORD (CONJ th h)))) THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]]]);;

let HT_SHEET_ALL = prove
 (`!ls policy ys bs ds hp rows ns.
    ht_read_lines bs = SOME ls /\ ht_lines (ht_sheet I 2 bs) = SOME rows /\
    ht_sheet_names rows = SOME ns /\ ALL ht_echo_syntax ys /\
    ht_full_fold policy (APPEND ls ys) ht_full_initial = SOME(ds,hp)
    ==> !d. MEM d ds ==> ht_sheet_seen ns d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP HT_SHEET_LINES h)) THEN
  ASM_REWRITE_TAC[option_INJ] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ECHO_CUT) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    SUBST1_TAC(MATCH_MP HT_ECHO_STATIC (CONJ h i)))) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j ->
    MP_TAC (MATCH_MP HT_SHEET_RUN (CONJ h (CONJ i j)))))) THEN
  REWRITE_TAC[ht_full_initial;FST;MEM]);;
