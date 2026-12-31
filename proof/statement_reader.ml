(* The first file is a list of statements with a signature. No theorem
   in that file can witness a type definition or an answer in the proof.
   A t line advances the index used by A. Only the index is checked here. *)
needs "../proof/request_reader.ml";;

(* The archived children have already had their application equations
   checked. Reading the type of the new node does not need another
   recursive well-typedness check of both subtrees. *)
let ht_application_type = new_recursive_definition term_RECURSION
 `(ht_application_type (Var s ty) <=> T) /\
  (ht_application_type (Equal ty) <=> T) /\
  (ht_application_type (Select ty) <=> T) /\
  (ht_application_type (Comb f x) <=>
     typeof f = Fun (typeof x) (codomain (typeof f))) /\
  (ht_application_type (Abs s ty b) <=> T)`;;

let ht_statement_term = new_recursive_definition list_RECURSION
 `(ht_statement_term tys tms [] = NONE) /\
  (ht_statement_term tys tms (CONS tag args) =
    ht_bind (ht_read_index (LENGTH tys) args) (\q.
      let ty = EL (FST q) tys in
      let rest = SND q in
      ht_bind (if tag = 100 then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_user s) ty))
               else if tag = 99 /\ ~(rest = [61]) /\ ~(rest = [64])
                    then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_const s) ty))
               else ht_candidate tms tag ty rest)
        (\tm. if ht_application_type tm /\ typeof tm = ty then SOME tm else NONE)))`;;

let HT_STATEMENT_TYPE = prove
 (`!t. ht_wt t ==> ht_application_type t`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_wt;ht_application_type] THEN ITAUT_TAC);;

let HT_STATEMENT_TERM = prove
 (`!tys tms l t. ht_full_term tys tms l = SOME t ==> ht_statement_term tys tms l = SOME t`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_full_term;ht_statement_term;ht_full_node;ht_typed_node;
              option_DISTINCT;LET_DEF;LET_END_DEF] THEN
  GEN_TAC THEN REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;UNWIND_THM1] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num#num list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num#num list` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x:term` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o check (is_cond o lhs o concl)) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ] THEN
  MESON_TAC[HT_STATEMENT_TYPE;ht_application_type]);;


let ht_statement_start = new_definition
 `ht_statement_start = ([]:ht_entry list,[]:type list,[]:term list,0)`;;

let ht_statement_step = new_definition
 `ht_statement_step line (ds,tys,tms,n) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds tys line) (\ty. SOME(ds,CONS ty tys,tms,n))
    else if ht_kind line = 2 then
      ht_bind (ht_statement_term tys tms line) (\tm. SOME(ds,tys,CONS tm tms,n))
    else if ht_kind line = 3 then SOME(ds,tys,tms,n+1)
    else if HD line = 67 then
      ht_bind (ht_full_define tms (TL line)) (\d. SOME(CONS d ds,tys,tms,n))
    else if HD line = 65 then
      ht_bind (ht_full_subset ds tys tms n (TL line))
        (\q. SOME(CONS (FST q) ds,tys,tms,n))
    else if HD line = 68 then
      ht_bind (ht_full_companion ds (TL line)) (\d. SOME(ds,tys,tms,n))
    else if ht_kind line = 4 \/ HD line = 88 \/
            MEM (HD line) [66;69;70;80;82;83;84;85;86;90]
         then SOME(ds,tys,tms,n) else NONE`;;

let ht_statement_prefix = new_recursive_definition list_RECURSION
 `(ht_statement_prefix [] st = SOME st) /\
  (ht_statement_prefix (CONS line lines) st =
      ht_bind (ht_statement_step line st) (ht_statement_prefix lines))`;;

let ht_statement_end = new_definition
 `ht_statement_end (ds,tys:type list,tms:term list,n:num) =
    if ht_signature ds then SOME(ds,[]:term list) else NONE`;;

(* ht_ask decodes every X against the term archive at its own position.
   Proof records cannot mask an X, even after the last requested theorem. *)
let ht_statement_fold = new_recursive_definition list_RECURSION
 `(ht_statement_fold [] st = ht_statement_end st) /\
  (ht_statement_fold (CONS line lines) st =
      ht_bind (ht_statement_step line st) (\st'.
      ht_bind (ht_ask line st) (\xs.
      ht_bind (ht_statement_fold lines st') (\gs.
        SOME(FST gs,APPEND xs (SND gs))))))`;;

let ht_read_statements = new_definition
 `ht_read_statements gs =
    ht_bind (ht_read_lines gs) (\ls. ht_statement_fold ls ht_statement_start)`;;

let HT_STATEMENT_COLLECT = prove
 (`!line lines st ds qs. ht_statement_fold (CONS line lines) st = SOME(ds,qs) ==>
    ?st' xs ys. ht_statement_step line st = SOME st' /\ ht_ask line st = SOME xs /\
                ht_statement_fold lines st' = SOME(ds,ys) /\ qs = APPEND xs ys`,
  REWRITE_TAC[ht_statement_fold;HT_BIND;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;

let HT_STATEMENT_SIGNATURE = prove
 (`!ls st ds qs. ht_statement_fold ls st = SOME(ds,qs) ==> ht_signature ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_statement_fold;ht_statement_end;
                HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_STATEMENT_COLLECT]]);;

let HT_READ_STATEMENTS_SIGNATURE = prove
 (`!gs ds qs. ht_read_statements gs = SOME(ds,qs) ==> ht_signature ds`,
  REWRITE_TAC[ht_read_statements;HT_BIND] THEN MESON_TAC[HT_STATEMENT_SIGNATURE]);;

let HT_STATEMENT_PREFIX = prove
 (`!pre rest st ds qs.
    ht_statement_fold (APPEND pre rest) st = SOME(ds,qs) ==>
    ?s ys. ht_statement_prefix pre st = SOME s /\
           ht_statement_fold rest s = SOME(ds,ys) /\ (!p. MEM p ys ==> MEM p qs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_statement_prefix;HT_BIND] THENL
   [MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_STATEMENT_COLLECT) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
       [`rest:(num list)list`;`st':ht_entry list#type list#term list#num`;
        `ds:ht_entry list`;`ys:term list`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[MEM_APPEND]]);;

(* Quantify over an arbitrary split of the framed bytes at an actual
   X line. The caller does not get to select which requests count. *)
let HT_READ_STATEMENTS_X = prove
 (`!gs ds qs pre args rest.
    ht_read_statements gs = SOME(ds,qs) /\
    ht_read_lines gs = SOME(APPEND pre (CONS (CONS 88 args) rest)) ==>
    ?s p. ht_statement_prefix pre ht_statement_start = SOME s /\
          ht_full_axiom (FST(SND(SND s))) args = SOME p /\
          (ht_flt_policy p \/ MEM p qs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_statements] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[ht_bind] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_STATEMENT_PREFIX) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_STATEMENT_COLLECT) THEN
  FIRST_ASSUM (MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ht_ask")) THEN
  REWRITE_TAC[ht_ask;HD;TL;HT_BIND;option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:term` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`s:ht_entry list#type list#term list#num`;`p:term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `ht_flt_policy p` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[MEM_APPEND;MEM]);;

let ht_statement_view = new_definition
 `ht_statement_view (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
                     names:(num list)list,req:ht_request) = (ds,tys,tms,LENGTH db)`;;

let HT_STATEMENT_RULE = prove
 (`!tys tms n line r. ht_read_inference tys tms n line = SOME r
      ==> MEM (HD line) [66;69;70;80;82;83;84;85;86;90]`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[HD]);;

let HT_STATEMENT_LABEL = prove
 (`!n names line s. ht_read_name n names line = SOME s ==> HD line = 47`,
  REWRITE_TAC[HT_READ_NAME] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[HD]);;

let HT_STATEMENT_PROJECT = prove
 (`!line st st'. ht_spec_step line st = SOME st' ==> ht_statement_step line (ht_statement_view st) = SOME(ht_statement_view st')`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_spec_step;ht_file_record;ht_before_record;
              ht_full_record;ht_statement_view;ht_statement_step] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN ASM_REWRITE_TAC[LENGTH;ADD1] THEN
  REWRITE_TAC[option_INJ;UNWIND_THM1] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HT_STATEMENT_TERM;HT_STATEMENT_RULE;HT_STATEMENT_LABEL;
    ARITH_RULE `~(47 = 67) /\ ~(47 = 65) /\ ~(47 = 68)`]);;

let HT_STATEMENT_ASK = prove
 (`!line st. ht_ask line (ht_statement_view st) = ht_ask line st`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ask;ht_statement_view;FST;SND]);;

let HT_STATEMENT_FOLD = prove
 (`!lines st ds qs. ht_signature ds /\ ht_spec_fold lines st = SOME(ds,qs)
      ==> ht_statement_fold lines (ht_statement_view st) = SOME(ds,qs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_fold;ht_spec_end;HT_OPTION_GUARD;
                ht_statement_fold;ht_statement_view;ht_statement_end;option_INJ;PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP)) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
       [`st':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;
        `ds:ht_entry list`;`ys:term list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM (fun th -> REWRITE_TAC[ht_statement_fold;MATCH_MP HT_STATEMENT_PROJECT th;
                                       HT_STATEMENT_ASK;ht_bind]) THEN
    ASM_REWRITE_TAC[ht_bind;FST;SND]]);;

(* Identical declaration list and request list, including multiplicity
   and order, whenever the proof-checking goals reader succeeds. *)
let HT_STATEMENT_COMPATIBLE = prove
 (`!gs ds qs. ht_read_spec gs = SOME(ds,qs) ==> ht_read_statements gs = SOME(ds,qs)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MP_TAC (CONJ (MATCH_MP HT_READ_GOALS_SIGNATURE th) th)) THEN
  REWRITE_TAC[ht_read_spec;ht_read_statements;HT_BIND] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `x:(num list)list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`x:(num list)list`;`ht_full_initial`;`ds:ht_entry list`;`qs:term list`]
     HT_STATEMENT_FOLD) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_full_initial;ht_statement_view;ht_statement_start;LENGTH]);;
