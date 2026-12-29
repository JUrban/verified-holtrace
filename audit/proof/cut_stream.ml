(* The type key proposal is shared between files. Each A record still
   needs a fresh operator and a checked witness. On merge, an earlier
   declaration can be reused only if the entire entry is identical. *)
needs "../proof/cut_context.ml";;

let ht_cut_key = new_recursive_definition ht_entry_RECURSION
 `(ht_cut_key ids (HDefine n t) = HDefine n t) /\
  (ht_cut_key ids (HSubset n k a r vs p) = HSubset n (ids n) a r vs p)`;;

let ht_cut_record = new_definition
 `ht_cut_record ids grant line (ds,tys,tms,db,names,req) =
    if ~(line = []) /\ HD line = 65 then
      if ht_full_replaceable req then
        ht_bind (ht_full_subset ds tys tms (LENGTH db) (TL line)) (\q.
          let d = ht_cut_key ids (FST q) in
          if ht_subset_test ds db (SND q) d
          then ht_full_install ds tys tms db names d else NONE)
      else NONE
    else ht_full_record grant line (ds,tys,tms,db,names,req)`;;

let HT_FULL_INSTALL_RETAINS = prove
 (`!ds tys tms db names d st. ht_full_install ds tys tms db names d = SOME st
    ==> ht_retains (FST st) ds`,
  REWRITE_TAC[ht_full_install;HT_OPTION_GUARD;option_INJ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[FST;HT_RETAINS_STEP]);;

let HT_FULL_RECORD_RETAINS = prove
 (`!policy line st st'. ht_full_record policy line st = SOME st'
    ==> ht_retains (FST st') (FST st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record;FST] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  TRY (FIRST_ASSUM (ACCEPT_TAC o MATCH_MP HT_FULL_INSTALL_RETAINS) THEN NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  TRY (REWRITE_TAC[ht_retains] THEN NO_TAC) THEN
  FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[FST] o MATCH_MP HT_FULL_INSTALL_RETAINS));;

let HT_CUT_RECORD = prove
 (`!ids grant line st st'.
    ht_full_live grant st /\ ht_cut_record ids grant line st = SOME st' ==>
    ht_full_live grant st' /\ ht_retains (FST st') (FST st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_cut_record;FST] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC[HT_OPTION_GUARD;HT_BIND;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[HT_FULL_INSTALL;HT_SUBSET_TEST;ht_full_live];
      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[FST] o MATCH_MP HT_FULL_INSTALL_RETAINS)];
    DISCH_THEN (fun th -> CONJ_TAC THENL [ACCEPT_TAC (MATCH_MP HT_FULL_RECORD th);
      ACCEPT_TAC (REWRITE_RULE[FST] (MATCH_MP HT_FULL_RECORD_RETAINS (CONJUNCT2 th)))])]);;

(* Parse / against the archive at that record, not at EOF. The ordinary
   record check independently enforces the name syntax and freshness.
   Publications cannot change the X policy of their own file. *)
let ht_cut_publish = new_definition
 `ht_cut_publish line (ds:ht_entry list,tys:type list,tms:term list,db,names:(num list)list,req) out =
    if ~(line = []) /\ HD line = 47 then
      if req = HIdle then
        ht_bind (ht_read_index (LENGTH db) (TL line)) (\q.
        ht_bind (ht_lookup db (FST q)) (\hp.
          if FST hp = [] then SOME(CONS (SND hp) out) else NONE))
      else NONE
    else SOME out`;;

let ht_cut_proved = new_definition
 `ht_cut_proved grant ds out <=> !p. MEM p out ==> ht_xproof grant ds [] p`;;

let HT_CUT_PUBLISH = prove
 (`!grant st out line more.
    ht_full_live grant st /\ ht_cut_proved grant (FST st) out /\
    ht_cut_publish line st out = SOME more ==>
    ht_cut_proved grant (FST st) more`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_live;FST;ht_cut_publish] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;FST;SND;HT_LOOKUP;option_INJ] THEN
  REWRITE_TAC[ht_cut_proved] THEN MESON_TAC[MEM;HT_FULL_GET]);;

let HT_FULL_SIGNATURE = prove
 (`!grant st. ht_full_live grant st ==> ht_signature (FST st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_live;FST] THEN MESON_TAC[HT_THEORY_SIGNATURE]);;

let HT_CUT_PROPAGATE = prove
 (`!grant ds es out.
    ht_cut_proved grant ds out /\ ht_signature es /\ ht_retains es ds ==>
    ht_cut_proved grant es out`,
  REWRITE_TAC[ht_cut_proved] THEN MESON_TAC[HT_XPROOF_WEAKEN]);;

let HT_CUT_STEP = prove
 (`!ids grant st out line more st'.
    ht_full_live grant st /\ ht_cut_proved grant (FST st) out /\
    ht_cut_publish line st out = SOME more /\ ht_cut_record ids grant line st = SOME st' ==>
    ht_full_live grant st' /\ ht_cut_proved grant (FST st') more`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let live,rest = CONJ_PAIR th in
    let past,last = CONJ_PAIR rest in
    let copied,step = CONJ_PAIR last in
    let pub = MATCH_MP HT_CUT_PUBLISH (CONJ live (CONJ past copied)) in
    let now,kept = CONJ_PAIR (MATCH_MP HT_CUT_RECORD (CONJ live step)) in
    ACCEPT_TAC (CONJ now (MATCH_MP HT_CUT_PROPAGATE
        (CONJ pub (CONJ (MATCH_MP HT_FULL_SIGNATURE now) kept))))));;

let ht_cut_end = new_definition
 `ht_cut_end (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
              names:(num list)list,req) out =
    if req = HIdle then SOME(ds,out:term list) else NONE`;;

let ht_cut_fold = new_recursive_definition list_RECURSION
 `(ht_cut_fold ids grant [] st out = ht_cut_end st out) /\
  (ht_cut_fold ids grant (CONS line lines) st out =
     ht_bind (ht_cut_publish line st out) (\more.
     ht_bind (ht_cut_record ids grant line st) (\st'.
       ht_cut_fold ids grant lines st' more)))`;;

let HT_CUT_FOLD = prove
 (`!ids grant lines st out ds ps.
    ht_full_live grant st /\ ht_cut_proved grant (FST st) out /\
    ht_cut_fold ids grant lines st out = SOME(ds,ps)
    ==> ht_theory grant ds /\ ht_cut_proved grant ds ps`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_cut_fold;ht_cut_end;ht_full_live;
      HT_OPTION_GUARD;FST;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[ht_cut_fold;HT_BIND] THEN ASM_MESON_TAC[HT_CUT_STEP]]);;

let ht_cut_file = new_definition
 `ht_cut_file ids grant bs =
    ht_bind (ht_read_lines bs) (\lines. ht_cut_fold ids grant lines ht_full_initial [])`;;

let HT_CUT_FILE = prove
 (`!ids grant bs ds ps. ht_cut_file ids grant bs = SOME(ds,ps)
    ==> ht_theory grant ds /\ ht_cut_proved grant ds ps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cut_file;HT_BIND] THEN
  DISCH_THEN(X_CHOOSE_THEN `lines:(num list)list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HT_CUT_FOLD THEN
  MAP_EVERY EXISTS_TAC [`ids:string->num`;`lines:(num list)list`;`ht_full_initial`;`[]:term list`] THEN
  ASM_REWRITE_TAC[ht_full_initial;ht_full_live;ht_cut_proved;MEM;ht_theory;ht_full_db;ALL]);;
