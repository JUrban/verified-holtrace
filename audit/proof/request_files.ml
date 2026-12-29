(* Number operators by name across the files, keeping independent local
   HOLTrace indices. Start each file with no terms, declarations or facts.
   Only hypothesis-free claims in earlier completed files can be imports. *)
needs "../proof/declaration_stream.ml";;

let ht_after_keys = new_recursive_definition list_RECURSION
 `(ht_after_keys [] = 3) /\
  (ht_after_keys (CONS h t) =
     let k = FST(SND h) in if k < ht_after_keys t then ht_after_keys t else SUC k)`;;

let ht_find_key = new_recursive_definition list_RECURSION
 `(ht_find_key [] n k = k) /\
  (ht_find_key (CONS h t) n k =
     if FST h = n then FST(SND h) else ht_find_key t n k)`;;

let ht_file_key = new_definition
 `ht_file_key src base ds n =
    if n = "prod" then 1 else if n = "num" then 2 else
    let known = APPEND (ht_operators src) (ht_operators base) in
    ht_find_key known n (ht_after_keys (APPEND known (ht_operators ds)))`;;

let ht_exports = new_definition
 `ht_exports db = MAP SND (FILTER (\hp:term list#term. FST hp = []) db)`;;

let HT_EXPORTS_PROVED = prove
 (`!grant ds db. ht_full_db grant ds db ==> ht_cut_proved grant ds (ht_exports db)`,
  REWRITE_TAC[ht_full_db;ht_cut_proved;ht_exports;GSYM ALL_MEM;
              MEM_MAP;MEM_FILTER;EXISTS_PAIR_THM;FST;SND;FORALL_PAIR_THM] THEN
  MESON_TAC[]);;

let ht_file_end = new_definition
 `ht_file_end (ds:ht_entry list,tys:type list,tms:term list,db,names:(num list)list,req) =
    if ht_unpublish req = HIdle then SOME(ds,ht_exports db) else NONE`;;

let ht_file_pass = new_recursive_definition list_RECURSION
 `(ht_file_pass src base grant [] st = ht_file_end st) /\
  (ht_file_pass src base grant (CONS line lines) st =
     ht_bind (ht_cut_record (ht_file_key src base (FST st)) grant line
                            (ht_before_record line st))
             (ht_file_pass src base grant lines))`;;

let HT_FILE_PASS = prove
 (`!src base grant lines st ds ps.
    ht_full_live grant st /\ ht_file_pass src base grant lines st = SOME(ds,ps)
    ==> ht_theory grant ds /\ ht_cut_proved grant ds ps`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_file_end;ht_file_pass;ht_full_live;
                HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN MESON_TAC[HT_EXPORTS_PROVED];
    REWRITE_TAC[ht_file_pass;HT_BIND] THEN ASM_MESON_TAC[HT_CUT_RECORD;HT_BEFORE_RECORD]]);;

let ht_file_add = new_definition
 `ht_file_add src base past bs =
    ht_bind (ht_read_lines bs) (\ls.
    ht_bind (ht_file_pass src base (ht_cut_grants ht_flt_policy past) ls ht_full_initial) (\r.
    ht_bind (ht_cut_merge base (FST r)) (\es.
       SOME(es,APPEND (SND r) past))))`;;

let HT_FILE_ADD = prove
 (`!src base past bs es more.
    ht_cut_context ht_flt_policy base past /\ ht_file_add src base past bs = SOME(es,more)
    ==> ht_cut_context ht_flt_policy es more`,
  REWRITE_TAC[ht_file_add;HT_BIND;EXISTS_PAIR_THM;FST;SND;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base")
    (X_CHOOSE_THEN `ls:(num list)list` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ds:ht_entry list` (X_CHOOSE_THEN `ps:term list`
      (CONJUNCTS_THEN2 (LABEL_TAC "pass")
       (X_CHOOSE_THEN `result:ht_entry list` STRIP_ASSUME_TAC))))))) THEN
  SUBST_ALL_TAC (ASSUME `result = es:ht_entry list`) THEN
  SUBST1_TAC (SYM (ASSUME `APPEND ps past = more:term list`)) THEN
  SUBGOAL_THEN `ht_full_live (ht_cut_grants ht_flt_policy past) ht_full_initial`
    (fun th -> USE_THEN "pass" (fun run ->
       STRIP_ASSUME_TAC (MATCH_MP HT_FILE_PASS (CONJ th run)))) THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_cut_context ht_flt_policy es past /\ ht_retains es ds`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_CUT_MERGE];ALL_TAC] THEN
  REWRITE_TAC[ht_cut_context;MEM_APPEND] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_cut_context];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THENL
   [MATCH_MP_TAC HT_CUT_PROOF THEN
    MAP_EVERY EXISTS_TAC [`past:term list`;`ds:ht_entry list`] THEN
    ASM_MESON_TAC[ht_cut_proved]; ASM_MESON_TAC[ht_cut_context]]);;

let ht_file_series = new_recursive_definition list_RECURSION
 `(ht_file_series src [] base past = SOME(base,past)) /\
  (ht_file_series src (CONS bs files) base past =
    ht_bind (ht_file_add src base past bs)
      (\r. ht_file_series src files (FST r) (SND r)))`;;

let HT_FILE_SERIES = prove
 (`!src files base past ds ps.
    ht_cut_context ht_flt_policy base past /\ ht_file_series src files base past = SOME(ds,ps)
    ==> ht_cut_context ht_flt_policy ds ps`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_file_series;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[ht_file_series;HT_BIND;EXISTS_PAIR_THM;FST;SND] THEN
    ASM_MESON_TAC[HT_FILE_ADD]]);;
