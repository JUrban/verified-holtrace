(* Structural induction is on the pattern, independently of the shape
   of sharing in the graph and of the growing allocation cursors. *)
needs "../../proof/bin_build_abstraction.ml";;

let HT_BB_FORMS = prove
 (`!n p g leaf i head v k f.
    ht_bin_bounds 1 n p /\ ht_bin_leaves leaf /\
    ht_bin_shape leaf (ht_bin_child n p g i) i (g i) head v k f /\ ~(val head < 1610612736)
    ==> ?x. ht_bin_live 1 n p x /\ ht_bin_live 1 n p v /\ ht_seek_low head = x /\
            (~bit 31 head /\ g i = HAppM (g x) (g v) \/
             ?name a. bit 31 head /\ g x = HVarM (ht_user name) a /\
                      g i = HAbsM (ht_user name) a (g v))`,
  REWRITE_TAC[ht_bin_shape;ht_bin_child;GSYM ht_seek_mark] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[ht_bin_leaves];ALL_TAC;ALL_TAC] THEN
  EXISTS_TAC `x:int32` THEN ht_bb_low `x:int32` THEN ASM_SIMP_TAC[HT_SEEK_MARK] THEN
  ASM_MESON_TAC[]);;

let HT_BB_DESCEND = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head buf s goal.
    (!l r. g i = HAppM l r ==> ht_bb_walk pc D K es bits mask l /\ ht_bb_walk pc D K es bits mask r) /\
    (!name a r. g i = HAbsM name a r ==> ht_bb_walk pc D K es bits mask r) /\
    ht_bb_atomic leaf /\ ht_bb_focus nodes D n p g b path i head s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+(if bit 31 head then 455 else 124)) /\
    read RAX s = word_zx (ht_bb_tag i buf) /\ ~(val head < 1610612736) /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "app")
    (CONJUNCTS_THEN2 (LABEL_TAC "abs") STRIP_ASSUME_TAC)) THEN
  ht_mt_reg `ht_bb_focus` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_focus]) THEN
  ht_mt_reg `ht_bb_env` (ASSUME_TAC o el 1 o CONJUNCTS o REWRITE_RULE[ht_bb_env]) THEN
  ht_bb_get "s" THEN ht_bb_parent_bound THEN ht_bb_first THEN
  SUBGOAL_THEN `u:int32 = head` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC (SPEC_ALL HT_BB_FORMS) THEN ANTS_TAC THENL [ht_mt_done_tac;ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `x:int32`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `name:string` (X_CHOOSE_THEN `a:ht_plain_type` STRIP_ASSUME_TAC))))))) THENL
   [USE_THEN "app" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    ht_bb_use HT_BB_APPLICATION (ht_bb_args @
       [`i:int32`;`buf:int64`;`head:int32`;`x:int32`;`v:int32`] @ ht_mt_end);
    USE_THEN "abs" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    ht_bb_use HT_BB_ABSTRACTION (ht_bb_args @
       [`i:int32`;`buf:int64`;`head:int32`;`x:int32`;`v:int32`;`name:string`;`a:ht_plain_type`] @ ht_mt_end)] THEN
  UNDISCH_TAC `read RIP s = word(pc+(if bit 31 (head:int32) then 455 else 124))` THEN ASM_REWRITE_TAC[]);;

let HT_BB_WALK = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    ht_bb_atomic leaf ==> !pat. ht_bb_walk pc D K es bits mask pat`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SEEK_INDUCT THEN
  X_GEN_TAC `pat:ht_plain_tm` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [ht_bb_walk] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN UNDISCH_THEN `(g:int32->ht_plain_tm) i = pat` (SUBST_ALL_TAC o SYM) THEN
  ht_bb_use HT_BB_ROUTE (ht_bb_args @ [`i:int32`] @ ht_mt_end) THEN
  X_GEN_TAC `head:int32` THEN DISCH_TAC THEN REWRITE_TAC[ht_bb_new] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
  ht_bb_use HT_BB_BRANCH (ht_bb_focus_args @ ht_bb_tail) THEN
  MAP_EVERY X_GEN_TAC [`buf:int64`;`u:x86state`] THEN STRIP_TAC THEN
  ht_bb_use HT_BB_DESCEND (ht_bb_focus_args @ [`buf:int64`;`u:x86state`;ht_bb_goal]));;
