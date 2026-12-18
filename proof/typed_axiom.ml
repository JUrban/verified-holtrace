(* The X record consumes the following t record with the same argument.
   Only the three fixed goal-side descriptors authorize a postulate. *)
needs "../../proof/typed_state.ml";;
needs "../../proof/axiom_handler.ml";;

let HT_TD_XA_VECTORS = prove
 (`!axs p. ht_xa_allow axs p <=> MEM (ht_expected_term p) (ht_xa_vectors axs)`,
  REWRITE_TAC[ht_xa_allow;ht_xa_vectors;MEM_MAP;MEM;
    ARITH_RULE `k < 3 <=> k = 0 \/ k = 1 \/ k = 2`] THEN MESON_TAC[]);;

let HT_TD_XA_POLICY = prove
 (`!axs. ht_xa_vectors axs = MAP ht_expected_term ht_flt_axioms ==>
    ht_xa_allow axs = ht_flt_policy /\ ht_xa_welltyped axs`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_xa_allow axs = ht_flt_policy` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM;HT_TD_XA_VECTORS;ht_flt_policy;MEM_MAP] THEN
    MESON_TAC[HT_EXPECT_INJ];ASM_REWRITE_TAC[ht_xa_welltyped;ht_flt_policy]] THEN
  MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_FLT_AXIOMS) THEN MESON_TAC[]);;

let HT_TD_XA_READ = prove
 (`!tms. LENGTH tms < 2 EXP 64 /\ ~(LENGTH tms = 0) ==>
    ht_full_axiom tms [33] = SOME(EL 0 tms) /\
    ht_read_claim tms [116;33] = SOME([],EL 0 tms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_index (LENGTH(tms:term list)) [33] 0 []` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_index;NOT_CONS_NIL;HD;TL;ht_short;ARITH;LT_NZ];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [GSYM HT_READ_INDEX]) THEN
  ASM_REWRITE_TAC[ht_full_axiom;ht_bind;FST;SND;HT_READ_CLAIM;ht_claim] THEN
  MAP_EVERY EXISTS_TAC [`[0]`;`[33]`] THEN REWRITE_TAC[ht_indices;MAP;APPEND] THEN
  EXISTS_TAC `[]:num list` THEN ASM_REWRITE_TAC[]);;

let HT_TD_XA_STEP = prove
 (`!axs ds tys tms db ns req.
    ht_xa_vectors axs = MAP ht_expected_term ht_flt_axioms /\
    ht_full_live ht_flt_policy (ds,tys,tms,db,ns,req) /\ ht_full_replaceable req /\
    LENGTH tms < 2 EXP 64 /\ ~(LENGTH tms = 0) /\ ht_xa_allow axs (EL 0 tms) ==>
    ht_td_step ht_flt_policy [88;33] (ds,tys,tms,db,ns,req) =
    SOME(ds,tys,tms,CONS ([],EL 0 tms) db,ns,HIdle)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_XA_POLICY) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC (MATCH_MP (GEN_REWRITE_RULE I [ht_xa_welltyped] k) h))) THEN
  SUBGOAL_THEN `ht_in_language ds (EL 0 tms)` ASSUME_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o BETA_RULE o SPEC `0` o GEN_REWRITE_RULE I [GSYM ALL_EL]) THEN
    ASM_REWRITE_TAC[LT_NZ];ALL_TAC] THEN
  MP_TAC(SPEC `tms:term list` HT_TD_XA_READ) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_xa_allow axs = ht_flt_policy`]) THEN
  ASM_REWRITE_TAC[ht_td_step;ht_full_record;ht_kind;ht_bind;ht_full_claim;ALL;
    NOT_CONS_NIL;HD;TL;ARITH_EQ;FST;SND]);;
