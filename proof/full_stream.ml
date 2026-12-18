(* One forward pass over all supported logical records, with a separate
   installation check and claim check. Unclaimed declaration theorems
   allocate no theorem slot. *)
needs "../proof/full_claim.ml";;

let ht_full_live = new_definition
 `ht_full_live policy (ds,tys,tms,db,names:(num list)list,req:ht_request) <=>
    ht_theory policy ds /\ ht_full_db policy ds db /\
    ALL (ht_type_ok (ht_arity ds)) tys /\ ALL ht_wt tms /\ ALL (ht_in_language ds) tms`;;

let ht_full_install = new_definition
 `ht_full_install ds tys tms db names d =
    if ht_can_declare ds d then
      SOME (CONS d ds,tys,tms,db,names,HIntroduce d (HD (ht_entry_facts d)))
    else NONE`;;

let HT_FULL_INSTALL = prove
 (`!policy ds tys tms db names req d st.
    ht_full_live policy (ds,tys,tms,db,names,req) /\ ht_inhabited policy ds d /\
    ht_full_install ds tys tms db names d = SOME st ==>
    ht_full_live policy st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_install;HT_OPTION_GUARD;option_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[ht_full_live])
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  SUBGOAL_THEN `ht_theory policy (CONS d ds)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_theory];ALL_TAC] THEN
  REWRITE_TAC[ht_full_live] THEN
  ASM_MESON_TAC[HT_FULL_WEAKEN;HT_RETAIN_TYPE;HT_RETAINS_STEP;GSYM ALL_MEM;
                HT_RETAIN_LANGUAGE]);;

let ht_full_replaceable = new_recursive_definition ht_request_RECURSION
 `(ht_full_replaceable HIdle <=> T) /\
  (ht_full_replaceable (HIntroduce d p) <=> ~ht_subset_entry d) /\
  (ht_full_replaceable (HOrdinary r) <=> F) /\
  (ht_full_replaceable (HPostulate p) <=> F)`;;

let ht_full_record = new_definition
 `ht_full_record policy line (ds,tys,tms,db,names,req) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds tys line) (\ty.
        if ht_type_ok (ht_arity ds) ty then SOME(ds,CONS ty tys,tms,db,names,req) else NONE)
    else if ht_kind line = 2 then
      ht_bind (ht_full_term tys tms line) (\tm.
        if ht_wt tm /\ ht_in_language ds tm then SOME(ds,tys,CONS tm tms,db,names,req)
        else NONE)
    else if ht_kind line = 3 then
      ht_bind (ht_read_claim tms line) (\hp.
        if ALL (ht_in_language ds) (CONS (SND hp) (FST hp)) /\
           ht_full_claim policy ds db req (FST hp) (SND hp)
        then SOME(ds,tys,tms,CONS hp db,names,HIdle) else NONE)
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH db) names line)
        (\name. SOME(ds,tys,tms,db,CONS name names,req))
    else if ~ht_full_replaceable req then NONE
    else if HD line = 67 then
      ht_bind (ht_full_define tms (TL line)) (ht_full_install ds tys tms db names)
    else if HD line = 65 then
      ht_bind (ht_full_subset ds tys tms (LENGTH db) (TL line)) (\q.
        if ht_subset_test ds db (SND q) (FST q)
        then ht_full_install ds tys tms db names (FST q) else NONE)
    else if HD line = 68 then
      ht_bind (ht_full_companion ds (TL line)) (\d.
        SOME(ds,tys,tms,db,names,HIntroduce d (HD (TL (ht_entry_facts d)))))
    else if HD line = 88 then
      ht_bind (ht_full_axiom tms (TL line)) (\p.
        if policy p then SOME(ds,tys,tms,db,names,HPostulate p) else NONE)
    else ht_bind (ht_read_inference tys tms (LENGTH db) line)
        (\r. if ht_admissible ds r then SOME(ds,tys,tms,db,names,HOrdinary r) else NONE)`;;

let HT_FULL_DEFINE = prove
 (`!policy ds tms args d.
    ht_full_define tms args = SOME d ==> ht_inhabited policy ds d`,
  REWRITE_TAC[ht_full_define;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ] THEN
  MESON_TAC[ht_inhabited]);;

let HT_FULL_RECORD = prove
 (`!policy line st st'. ht_full_live policy st /\ ht_full_record policy line st = SOME st'
      ==> ht_full_live policy st'`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  TRY (FIRST_ASSUM (fun th ->
    let f = fst(strip_comb(lhs(concl th))) in
    if fst(dest_const f) = "ht_full_install"
    then ASM_MESON_TAC[HT_FULL_INSTALL;HT_FULL_DEFINE;HT_SUBSET_TEST;ht_full_live]
    else failwith "not an installation") THEN NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_full_live]) THEN
  REWRITE_TAC[ht_full_live;ALL] THEN
  REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_full_db;ALL] THEN
  ASM_MESON_TAC[HT_FULL_CLAIM;ht_full_db]);;

let ht_full_initial = new_definition
 `ht_full_initial = ([]:ht_entry list,[]:type list,[]:term list,
                     []:(term list#term)list,[]:(num list)list,HIdle)`;;

let ht_full_finish = new_definition
 `ht_full_finish (ds:ht_entry list,tys:type list,tms:term list,db,names:(num list)list,req) =
    if req = HIdle then ht_bind (ht_lookup db 0) (\hp. SOME(ds,hp)) else NONE`;;

let ht_full_fold = new_recursive_definition list_RECURSION
 `(ht_full_fold policy [] st = ht_full_finish st) /\
  (ht_full_fold policy (CONS line lines) st =
      ht_bind (ht_full_record policy line st) (ht_full_fold policy lines))`;;

let ht_full_check = new_definition
 `ht_full_check policy bs =
    ht_bind (ht_read_lines bs) (\lines. ht_full_fold policy lines ht_full_initial)`;;

let HT_FULL_FOLD = prove
 (`!policy lines st ds h p.
    ht_full_live policy st /\ ht_full_fold policy lines st = SOME(ds,h,p)
    ==> ht_theory policy ds /\ ht_xproof policy ds h p`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_fold;ht_full_finish;ht_full_live;
     HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;HT_LOOKUP;option_INJ;PAIR_EQ] THEN
    MESON_TAC[HT_FULL_GET];
    REWRITE_TAC[ht_full_fold;HT_BIND] THEN ASM_MESON_TAC[HT_FULL_RECORD]]);;

let HT_FULL_SOUND = prove
 (`!policy bs ds h p. ht_full_check policy bs = SOME(ds,h,p)
      ==> ht_theory policy ds /\ ht_xproof policy ds h p /\
          ALL (ht_in_language ds) (CONS p h) /\ ALL (\t. t has_type Bool) (CONS p h) /\
          ht_unique_hyps h`,
  REWRITE_TAC[ht_full_check;HT_BIND] THEN
  SUBGOAL_THEN `!policy. ht_full_live policy ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];
    ASM_MESON_TAC[HT_FULL_FOLD;HT_XPROOF_FORMED]]);;
