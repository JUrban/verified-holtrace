(* The X record consumes the following t record with the same argument.
   Only the three fixed goal-side descriptors authorize a postulate. *)
needs "../../proof/typed_state.ml";;
needs "../../proof/axiom_handler.ml";;

let HT_TD_XA_VECTORS = prove
 (`!axs p. ht_xa_allow axs p <=> MEM (ht_expected_term p) (ht_xa_vectors axs)`,
  REWRITE_TAC[ht_xa_allow;ht_xa_vectors;MEM_MAP;MEM;
    ARITH_RULE `k < 3 <=> k = 0 \/ k = 1 \/ k = 2`] THEN MESON_TAC[]);;

let HT_TD_XA_POLICY = prove
 (`!axs. ht_xa_vectors axs = MAP ht_expected_term (ht_task_axioms job) ==>
    ht_xa_allow axs = (ht_task_policy job) /\ ht_xa_welltyped axs`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_xa_allow axs = (ht_task_policy job)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM;HT_TD_XA_VECTORS;ht_task_policy;MEM_MAP] THEN
    MESON_TAC[HT_EXPECT_INJ];ASM_REWRITE_TAC[ht_xa_welltyped;ht_task_policy]] THEN
  MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_TASK_FIELDS) THEN MESON_TAC[]);;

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
    ht_xa_vectors axs = MAP ht_expected_term (ht_task_axioms job) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,ns,req) /\ ht_full_replaceable req /\
    LENGTH tms < 2 EXP 64 /\ ~(LENGTH tms = 0) /\ ht_xa_allow axs (EL 0 tms) ==>
    ht_td_step (ht_task_policy job) [88;33] (ds,tys,tms,db,ns,req) =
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
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_xa_allow axs = (ht_task_policy job)`]) THEN
  ASM_REWRITE_TAC[ht_td_step;ht_full_record;ht_kind;ht_bind;ht_full_claim;ALL;
    NOT_CONS_NIL;HD;TL;ARITH_EQ;FST;SND]);;

let ht_td_xa_handler_spec =
 `!pc entry stack ra ctx nb tb mb axs names types nodes tms a xs u more wait
     cells ends used room limit db ds tys ns req.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_xa_vectors axs = MAP ht_expected_term (ht_task_axioms job) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,ns,req) /\ (wait = word 0 ==> ht_full_replaceable req) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3421) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\
          read R12 s = u /\ read R13 s = word(LENGTH more) /\
          ht_input s a xs /\ ht_input s u more /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
          ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s /\
          (!t. ht_protected [(ht_oc_area stack,3146120)] s t ==>
               ht_ot_data pc stack ra ctx cells ends used room limit tms db t))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/
           ?tail. ht_ax_tail 88 xs more tail /\ xs = [word 33] /\
             read R12 s = ht_ax_cursor 88 xs u /\ read R13 s = word(LENGTH tail) /\
             read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
             read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
             read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
             ht_archive cells ends (SUC used) tms (CONS ([],EL 0 tms) db) s /\
             ht_td_step (ht_task_policy job) (CONS 88 (MAP val xs)) (ds,tys,tms,db,ns,req) =
             SOME(ds,tys,tms,CONS ([],EL 0 tms) db,ns,HIdle)))
     (ht_xa_frame stack ctx cells ends room limit)`;;

let HT_TD_XA_HANDLER = prove
 (ht_td_xa_handler_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_TD_XA_POLICY) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`[]:(string#term)list`,`env:(string#term)list`;`F`,`fresh:bool`;
      `NONE:ht_rule option`,`pending:ht_rule option`] (SPEC_ALL HT_XA_HANDLER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `rest:byte list` THEN
  ASM_REWRITE_TAC[ht_ax_tail;ht_ax_cursor;LENGTH;MAP;ARITH] THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_XA_TAIL THEN REFL_TAC;ALL_TAC] THEN
  CONV_TAC WORD_REDUCE_CONV THEN MATCH_MP_TAC HT_TD_XA_STEP THEN
  EXISTS_TAC `axs:num->int64#int16 list` THEN ASM_SIMP_TAC[]);;
