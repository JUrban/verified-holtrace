(* The caller invariant remembers the state just after saving the five
   arguments. The last suspended ID may change on every request. *)
needs "../../proof/bin_instance_hold.ml";;

let ht_bi_fixed = new_definition
 `ht_bi_fixed pc stack ra ctx work base tmp t <=>
    bytes_loaded t (word pc) ht_bin_instance_mc /\
    read (memory :> bytes64 stack) t = ra /\
    ht_lf_header base ctx tmp t /\
    read (memory :> bytes64 (word_sub work (word 8))) t = base`;;

let ht_bi_run = new_definition
 `ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H <=>
    ht_bi_space pc stack nodes nt ctx ctl work base tmp /\
    ht_bi_fixed pc stack ra ctx work base tmp e /\ ht_bi_saved stack nodes nt ctx ctl work e /\
    H = ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp) e`;;

let HT_BI_FIXED = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp s t.
    ht_bi_space pc stack nodes nt ctx ctl work base tmp /\
    ht_bi_fixed pc stack ra ctx work base tmp s /\
    ht_bin_preserve (ht_bi_writes stack nodes nt ctx ctl work base tmp) s t
    ==> ht_bi_fixed pc stack ra ctx work base tmp t`,
  REWRITE_TAC[ht_bi_space;ht_bi_fixed;ht_lf_header;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_sub base (word 16),8)) (ht_bi_writes stack nodes nt ctx ctl work base tmp) /\
    ALL (nonoverlapping (word_sub base (word 8),8)) (ht_bi_writes stack nodes nt ctx ctl work base tmp)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_bi_writes;ALL_APPEND;ht_bb_zones;ALL]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[ht_bi_writes;ALL_APPEND;ht_bb_zones;ALL] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
  MAP_EVERY EXISTS_TAC [`ht_bi_writes stack nodes nt ctx ctl work base tmp`;`s:x86state`] THEN
  ASM_REWRITE_TAC[]);;

let HT_BI_SAVED = prove
 (`!pc stack nodes nt ctx ctl work base tmp e t.
    ht_bi_space pc stack nodes nt ctx ctl work base tmp /\
    ht_bi_saved stack nodes nt ctx ctl work e /\
    ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp) e t
    ==> ht_bi_saved stack nodes nt ctx ctl work t`,
  REWRITE_TAC[ht_bb_caller] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. ALL (nonoverlapping (a,8))
       (ht_bb_writes (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp)))
       [word_sub stack (word 16);word_sub stack (word 24);word_sub stack (word 32);
        word_sub stack (word 40);word_sub stack (word 48)]` MP_TAC THENL
   [ht_mt_reg `ht_bi_space` (STRIP_ASSUME_TAC o REWRITE_RULE ht_bi_rules_space) THEN
    REWRITE_TAC ht_bi_rules_space THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_bi_saved]) THEN ASM_SIMP_TAC[ht_bi_saved]]);;

let HT_BI_READ = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H t.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\ H t ==>
    ht_bi_fixed pc stack ra ctx work base tmp t /\ ht_bi_saved stack nodes nt ctx ctl work t`,
  REWRITE_TAC[ht_bi_run] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN HT_BIN_HAVE HT_BI_SAVED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BI_FIXED THEN MAP_EVERY EXISTS_TAC
    [`nodes:int64`;`nt:int64`;`ctl:int64`;`e:x86state`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BI_FULL THEN EXISTS_TAC `e:x86state` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[ht_bin_preserve]);;

let HT_BI_STEP = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H s t ws.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\ H s /\ ht_bin_preserve ws s t /\
    (!r. ALL (nonoverlapping r) (ht_bi_extra stack base ctx tmp) ==> ALL (nonoverlapping r) ws)
    ==> H t`,
  REWRITE_TAC[ht_bi_run] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC HT_BI_BORROW THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`ws:(int64#num)list`] THEN ASM_REWRITE_TAC[]);;
