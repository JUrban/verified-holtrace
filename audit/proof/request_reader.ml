(* The goals file is a specification. A postulate in this pass can
   never authorize a step in the separate proof file. Collect the X
   operands themselves, irrespective of theorem labels or duplication. *)
needs "Model/syntax.ml";;
needs "../proof/declaration_stream.ml";;
needs "../proof/plain_theory.ml";;

let ht_spec_step = new_definition
 `ht_spec_step = ht_file_record (\p. T)`;;

let ht_spec_prefix = new_recursive_definition list_RECURSION
 `(ht_spec_prefix [] st = SOME st) /\
  (ht_spec_prefix (CONS line lines) st =
      ht_bind (ht_spec_step line st) (ht_spec_prefix lines))`;;

let ht_spec_end = new_definition
 `ht_spec_end (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
               names:(num list)list,req) =
    if ht_unpublish req = HIdle then SOME(ds,[]:term list) else NONE`;;

let ht_ask = new_definition
 `ht_ask line st =
    if HD line = 88 then
      ht_bind (ht_full_axiom (FST(SND(SND st))) (TL line))
        (\p. SOME(if ht_flt_policy p then [] else [p]))
    else SOME []`;;

let ht_spec_fold = new_recursive_definition list_RECURSION
 `(ht_spec_fold [] st = ht_spec_end st) /\
  (ht_spec_fold (CONS line lines) st =
      ht_bind (ht_spec_step line st) (\st'.
      ht_bind (ht_ask line st) (\xs.
      ht_bind (ht_spec_fold lines st') (\gs.
        SOME(FST gs,APPEND xs (SND gs))))))`;;

let ht_read_spec = new_definition
 `ht_read_spec gs =
    ht_bind (ht_read_lines gs) (\ls. ht_spec_fold ls ht_full_initial)`;;

let HT_COLLECT_STEP = prove
 (`!line lines st ds qs. ht_spec_fold (CONS line lines) st = SOME(ds,qs) ==>
    ?st' xs ys. ht_spec_step line st = SOME st' /\ ht_ask line st = SOME xs /\
                ht_spec_fold lines st' = SOME(ds,ys) /\ qs = APPEND xs ys`,
  REWRITE_TAC[ht_spec_fold;HT_BIND;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;

let HT_GOAL_PREFIX = prove
 (`!pre rest st ds qs.
    ht_spec_fold (APPEND pre rest) st = SOME(ds,qs) ==>
    ?s ys. ht_spec_prefix pre st = SOME s /\
           ht_spec_fold rest s = SOME(ds,ys) /\ (!p. MEM p ys ==> MEM p qs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_spec_prefix;HT_BIND] THENL
   [MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
       [`rest:(num list)list`;`st':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;
        `ds:ht_entry list`;`ys:term list`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[MEM_APPEND]]);;

(* Quantify over an arbitrary split of the framed bytes at an actual
   X line. The caller does not get to select which requests count. *)
let HT_READ_GOALS_X = prove
 (`!gs ds qs pre args rest.
    ht_read_spec gs = SOME(ds,qs) /\
    ht_read_lines gs = SOME(APPEND pre (CONS (CONS 88 args) rest)) ==>
    ?s p. ht_spec_prefix pre ht_full_initial = SOME s /\
          ht_full_axiom (FST(SND(SND s))) args = SOME p /\
          (ht_flt_policy p \/ MEM p qs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_spec] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[ht_bind] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_GOAL_PREFIX) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP) THEN
  FIRST_ASSUM (MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ht_ask")) THEN
  REWRITE_TAC[ht_ask;HD;TL;HT_BIND;option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:term` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`s:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;`p:term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `ht_flt_policy p` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[MEM_APPEND;MEM]);;

let HT_GOALS_SIGNATURE = prove
 (`!lines st ds qs.
    ht_full_live (\p. T) st /\ ht_spec_fold lines st = SOME(ds,qs)
    ==> ht_signature ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_fold;ht_spec_end;ht_full_live;
                HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN MESON_TAC[HT_THEORY_SIGNATURE];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_spec_step]) THEN
    ASM_MESON_TAC[HT_FILE_RECORD]]);;

let HT_READ_GOALS_SIGNATURE = prove
 (`!gs ds qs. ht_read_spec gs = SOME(ds,qs) ==> ht_signature ds`,
  SUBGOAL_THEN `ht_full_live (\p. T) ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];
    REWRITE_TAC[ht_read_spec;HT_BIND] THEN ASM_MESON_TAC[HT_GOALS_SIGNATURE]]);;
