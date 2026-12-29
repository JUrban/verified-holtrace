(* A separate stream version for experiments with omitted claims. A line
   starting with I has exactly one fixed-arity inference after the I.
   Its theorem is available immediately. The normal header and the
   acceptance relation for HOLTrace 1 are unchanged. *)
needs "../proof/direct.ml";;
needs "../proof/host_fermat.ml";;

let ht_implicit_emit = new_definition
 `ht_implicit_emit ds db r =
    if ht_fixed_rule r /\ ht_admissible ds r then
      ht_bind (ht_eval r db) (\hp.
        if ALL (ht_in_language ds) (CONS (SND hp) (FST hp)) /\ ht_matches hp hp
        then SOME hp else NONE)
    else NONE`;;

let HT_IMPLICIT_EMIT = prove
 (`!policy ds db r h p.
     ht_theory policy ds /\ ht_full_db policy ds db /\
     ht_implicit_emit ds db r = SOME(h,p)
     ==> ht_xproof policy ds h p`,
  REWRITE_TAC[ht_implicit_emit;HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;
    option_INJ;PAIR_EQ;HT_EVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FULL_CLAIM THEN
  MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`HOrdinary r`] THEN
  ASM_REWRITE_TAC[ht_full_claim;HT_SET_STEP] THEN ASM_MESON_TAC[]);;

let ht_implicit_push = new_definition
 `ht_implicit_push line (ds,tys,tms,db,names:(num list)list,req) =
    if ht_full_replaceable req then
      ht_bind (ht_read_inference tys tms (LENGTH db) line) (\r.
      ht_bind (ht_implicit_emit ds db r) (\hp.
        SOME(ds,tys,tms,CONS hp db,names,HIdle)))
    else NONE`;;

let HT_IMPLICIT_PUSH = prove
 (`!policy line st st'. ht_full_live policy st /\ ht_implicit_push line st = SOME st'
      ==> ht_full_live policy st'`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_implicit_push;HT_OPTION_GUARD;HT_BIND;
              EXISTS_PAIR_THM;option_INJ;PAIR_EQ;ht_full_live] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_full_db]) THEN
  ASM_REWRITE_TAC[ht_full_db;ALL] THEN ASM_MESON_TAC[ht_full_db;HT_IMPLICIT_EMIT]);;

let ht_implicit_record = new_definition
 `ht_implicit_record policy line st =
    if ~(line = []) /\ HD line = 73 then ht_implicit_push (TL line) st
    else ht_full_record policy line st`;;

let HT_IMPLICIT_RECORD = prove
 (`!policy line st st'. ht_full_live policy st /\ ht_implicit_record policy line st = SOME st'
      ==> ht_full_live policy st'`,
  REWRITE_TAC[ht_implicit_record] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN MESON_TAC[HT_IMPLICIT_PUSH;HT_FULL_RECORD]);;

let ht_implicit_fold = new_recursive_definition list_RECURSION
 `(ht_implicit_fold policy [] st = ht_full_finish st) /\
  (ht_implicit_fold policy (CONS line lines) st =
      ht_bind (ht_implicit_record policy line st) (ht_implicit_fold policy lines))`;;

let HT_IMPLICIT_FOLD = prove
 (`!policy lines st ds h p.
    ht_full_live policy st /\ ht_implicit_fold policy lines st = SOME(ds,h,p)
    ==> ht_theory policy ds /\ ht_xproof policy ds h p`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_implicit_fold;ht_full_finish;ht_full_live;
     HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;HT_LOOKUP;option_INJ;PAIR_EQ] THEN
    MESON_TAC[HT_FULL_GET];
    REWRITE_TAC[ht_implicit_fold;HT_BIND] THEN ASM_MESON_TAC[HT_IMPLICIT_RECORD]]);;

let ht_implicit_check = new_definition
 `ht_implicit_check policy bs =
    ht_bind (ht_lines bs) (\ls.
      if ~(ls = []) /\ HD ls = ht_text "HOLTrace 1 implicit-1"
      then ht_implicit_fold policy (TL ls) ht_full_initial else NONE)`;;

let HT_IMPLICIT_CHECK_SOUND = prove
 (`!policy bs ds h p. ht_implicit_check policy bs = SOME(ds,h,p)
      ==> ht_theory policy ds /\ ht_xproof policy ds h p`,
  REWRITE_TAC[ht_implicit_check;HT_BIND;HT_OPTION_GUARD] THEN
  SUBGOAL_THEN `!policy. ht_full_live policy ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];
    ASM_MESON_TAC[HT_IMPLICIT_FOLD]]);;

let ht_implicit_fermat = new_definition
 `ht_implicit_fermat bs =
    ht_bind (ht_implicit_check ht_flt_policy bs)
      (\r. if SND r = ([],ht_flt_goal) /\ ALL (\d. MEM d (FST r)) ht_flt_plan
           then SOME(FST r) else NONE)`;;

let HT_IMPLICIT_FERMAT = prove
 (`!bs ds. ht_implicit_fermat bs = SOME ds ==> ht_pflt_result (MAP ht_translate ds)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_PFLT_DERIVED THEN
  UNDISCH_TAC `ht_implicit_fermat bs = SOME ds` THEN
  REWRITE_TAC[ht_implicit_fermat;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
    option_INJ;PAIR_EQ;ht_flt_context;ht_retains;GSYM ALL_MEM] THEN
  MESON_TAC[HT_IMPLICIT_CHECK_SOUND]);;

let HT_IMPLICIT_ARITH = prove
 (`!bs ds. ht_implicit_fermat bs = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ACCEPT_TAC (MATCH_MP HT_PFLT_ARITH (MATCH_MP HT_IMPLICIT_FERMAT th))));;
