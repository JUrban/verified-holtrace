(* Claims in the middle of a file, including a file with no requested
   goals. Characterise occurrences by the actual parser and the state
   reached before the line. The final theory may have grown since then. *)
needs "Model/syntax.ml";;
needs "../proof/full_stream.ml";;
needs "../proof/plain_context.ml";;

let ht_full_archive = new_definition
 `ht_full_archive (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
                  names:(num list)list,req:ht_request) = db`;;

let HT_FULL_ARCHIVE_GROWS = prove
 (`!policy line st st' hp.
     ht_full_record policy line st = SOME st' /\ MEM hp (ht_full_archive st)
     ==> MEM hp (ht_full_archive st')`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record;ht_full_archive] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[MEM]);;

let HT_FULL_ARCHIVE_FINAL = prove
 (`!policy lines st ds h p k q.
     ht_full_live policy st /\ ht_full_fold policy lines st = SOME(ds,h,p) /\
     MEM (k,q) (ht_full_archive st)
     ==> ht_xproof policy ds k q`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_fold;ht_full_finish;ht_full_live;
                ht_full_archive;ht_full_db;GSYM ALL_MEM;HT_OPTION_GUARD;HT_BIND;
                EXISTS_PAIR_THM;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[ht_full_fold;HT_BIND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[HT_FULL_ARCHIVE_GROWS;HT_FULL_RECORD]]);;

let ht_has_claim = new_recursive_definition list_RECURSION
 `(ht_has_claim policy [] st hp <=> F) /\
  (ht_has_claim policy (CONS line lines) st hp <=>
    (ht_kind line = 3 /\ ht_read_claim (FST(SND(SND st))) line = SOME hp) \/
    (?st'. ht_full_record policy line st = SOME st' /\
           ht_has_claim policy lines st' hp))`;;

let HT_FULL_ARCHIVE_CLAIM = prove
 (`!policy line st st' hp.
    ht_kind line = 3 /\ ht_read_claim (FST(SND(SND st))) line = SOME hp /\
    ht_full_record policy line st = SOME st' ==> MEM hp (ht_full_archive st')`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record;ht_full_archive] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[ARITH;ht_bind;HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN
  MESON_TAC[MEM]);;

let HT_FOLD_EVERY_CLAIM = prove
 (`!policy lines st ds h p k q.
     ht_full_live policy st /\ ht_full_fold policy lines st = SOME(ds,h,p) /\
     ht_has_claim policy lines st (k,q)
     ==> ht_xproof policy ds k q`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_has_claim;ht_full_fold;HT_BIND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_FULL_ARCHIVE_FINAL THEN
    ASM_MESON_TAC[HT_FULL_RECORD;HT_FULL_ARCHIVE_CLAIM];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[HT_FULL_RECORD;option_INJ]]);;

let HT_FULL_EVERY_CLAIM = prove
 (`!policy bs ds h p lines k q.
    ht_full_check policy bs = SOME(ds,h,p) /\ ht_read_lines bs = SOME lines /\
    ht_has_claim policy lines ht_full_initial (k,q)
    ==> ht_xproof policy ds k q /\
        ht_pderives (IMAGE ht_decode_tm policy) (MAP ht_translate ds)
          (IMAGE ht_to_view (set_of_list k)) (ht_to_view q)`,
  SUBGOAL_THEN `!policy. ht_full_live policy ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];
    REWRITE_TAC[ht_full_check;HT_BIND] THEN
    ASM_MESON_TAC[HT_FOLD_EVERY_CLAIM;option_INJ;HT_XPROOF_PLAIN]]);;

(* The Boolean operation used at each internal node of the goal tree.
   This identity is in host HOL. HT_FULL_EVERY_CLAIM above applies directly
   to the checked leaf claims, without any decoding of the tree. *)
let HT_GOAL_PAIR = prove
 (`!p q:bool.
    ((\f:bool->bool->bool. f p q) =
     (\f. f ((\x:bool. x) = (\x. x)) ((\x:bool. x) = (\x. x)))) <=>
    p /\ q`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC (AP_THM th `\(a:bool) (b:bool). a`) THEN
                         MP_TAC (AP_THM th `\(a:bool) (b:bool). b`)) THEN
    REWRITE_TAC[] THEN MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let HT_GOAL_ABS = prove
 (`!g:A->bool.
    ((\x. g x) = (\x. ((\p:bool. p) = (\p. p)))) <=> (!x. g x)`,
  REWRITE_TAC[FUN_EQ_THM]);;
