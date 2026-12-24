(* After the last answer the engine may reconstruct companion laws.
   These rows cannot supply any answer or extend the declaration history. *)

let HT_ECHO_TAGS = prove
 (`!lines src tys tms wait ps. ht_echo_rows lines src tys tms wait = SOME ps
      ==> ALL ht_echo_syntax lines`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ht_echo_rows] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]) THEN
  REWRITE_TAC[HT_BIND;option_INJ] THEN REPEAT STRIP_TAC THEN
  TRY (FIRST_X_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      MATCH_ACCEPT_TAC (MATCH_MP h i))) THEN NO_TAC) THEN
  TRY (FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC o check(is_disj o concl))) THEN
  ASM_REWRITE_TAC[ALL] THEN
  TRY (REWRITE_TAC[ht_echo_syntax;ht_kind;HD;ARITH] THEN NO_TAC) THEN
  TRY (REWRITE_TAC[GSYM ALL_MEM] THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[GSYM ALL_MEM;ht_law_tail] o check (fun h -> is_comb(concl h) && rator(concl h) = `ALL ht_law_tail`)) THEN MESON_TAC[] THEN NO_TAC) THEN
  ASM_REWRITE_TAC[ht_echo_syntax] THEN ASM_MESON_TAC[ht_echo_ref]);;

let HT_ECHO_STATIC_STEP = prove
 (`!line policy ds tys tms db names req u.
   ht_echo_syntax line /\ ht_full_record policy line (ds,tys,tms,db,names,req) = SOME u
   ==> FST u = ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_syntax;ht_full_record] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN REWRITE_TAC[FST]);;

let HT_ECHO_STATIC = prove
 (`!lines policy st es hp.
    ALL ht_echo_syntax lines /\ ht_full_fold policy lines st = SOME(es,hp)
    ==> es = FST st`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_fold;ht_full_finish;HT_BIND;HT_OPTION_GUARD;option_INJ;PAIR_EQ;FST] THEN MESON_TAC[];
    REWRITE_TAC[ALL;ht_full_fold;HT_BIND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      SUBST1_TAC (MATCH_MP th (CONJ h i))))) THEN
    FIRST_X_ASSUM (MP_TAC o check (fun h -> fst(strip_comb(lhs(concl h))) = `ht_full_record`)) THEN
    SPEC_TAC(`st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`,
             `st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`) THEN
    REWRITE_TAC[FORALL_PAIR_THM;FST] THEN ASM_MESON_TAC[HT_ECHO_STATIC_STEP]]);;

let ht_echo_tail tys tms wait ps db req =
  FIRST_X_ASSUM (MP_TAC o SPECL
    [`src:ht_entry list`;tys;tms;wait;ps;`policy:term->bool`;`ds:ht_entry list`;
     `us:type list`;`vs:term list`;db;`names:(num list)list`;req;`hp:term list#term`]) THEN
  ASM_REWRITE_TAC[APPEND;ht_full_replaceable];;

let HT_LAW_END = prove
 (`!line lines policy ds tys tms db names req hp.
    ~(line = []) /\ (HD line = 68 \/ HD line = 82) /\
    ht_full_fold policy (CONS line lines) (ds,tys,tms,db,names,req) = SOME(ds,hp)
    ==> ht_full_replaceable req`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_fold;HT_BIND] THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_full_record] o
      check (fun h -> is_eq(concl h) && fst(strip_comb(lhs(concl h))) = `ht_full_record`)) THEN
  ASM_REWRITE_TAC[ht_kind;ARITH] THEN
  ASM_CASES_TAC `ht_full_replaceable req` THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let HT_ECHO_ROWS = prove
 (`!lines src tys tms wait ps policy ds us vs db names req hp.
    ht_signature ds /\ ht_retains ds src /\
    (wait ==> ?i. req = HOrdinary(HInst i [])) /\
    ht_echo_rows lines src tys tms wait = SOME ps /\
    ht_full_fold policy lines (ds,APPEND tys us,APPEND tms vs,db,names,req) = SOME(ds,hp)
    ==> (wait \/ ht_full_replaceable req) /\ ALL (ht_echo_origin db) ps`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_echo_rows;option_DISTINCT] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `h:num list = []` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `wait:bool` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;option_INJ;ht_full_fold] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MP_TAC(ISPEC `tms:term list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:term` (X_CHOOSE_THEN `ms:term list` SUBST_ALL_TAC)) THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[APPEND;HD]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ECHO_CLAIM) THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun h -> rhs(concl h) = `ps:term list`)) THEN
    MATCH_MP_TAC HT_ECHO_CHAIN THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_echo_origin] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[APPEND]) THEN
    ht_echo_tail `tys:type list` `CONS q ms:term list` `F` `x:term list`
      `CONS ([],q) db:(term list#term)list` `HIdle`;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[ht_full_fold;HT_BIND] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `(x':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request) = (ds,APPEND (CONS x tys) us,APPEND tms vs,db,names,req)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC HT_ECHO_TYPE_STEP THEN ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[APPEND]) THEN
    ht_echo_tail `CONS x tys:type list` `tms:term list` `F` `ps:term list`
      `db:(term list#term)list` `req:ht_request`;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[ht_full_fold;HT_BIND] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `(x':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request) = (ds,APPEND tys us,APPEND (CONS x tms) vs,db,names,req)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC HT_ECHO_TERM_STEP THEN ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[APPEND]) THEN
    ht_echo_tail `tys:type list` `CONS x tms:term list` `F` `ps:term list`
      `db:(term list#term)list` `req:ht_request`;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[ht_full_fold;HT_BIND] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      STRIP_ASSUME_TAC (MATCH_MP HT_ECHO_REF (CONJ h i)))) THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    ht_echo_tail `tys:type list` `tms:term list` `T` `ps:term list`
      `db:(term list#term)list` `HOrdinary(HInst i [])` THEN MESON_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;option_INJ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC))) THEN
    REWRITE_TAC[ALL] THEN DISCH_TAC THEN MATCH_MP_TAC HT_LAW_END THEN
    MAP_EVERY EXISTS_TAC [`h:num list`;`t:(num list)list`;`policy:term->bool`;
      `ds:ht_entry list`;`APPEND tys us:type list`;`APPEND tms vs:term list`;
      `db:(term list#term)list`;`names:(num list)list`;`hp:term list#term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
