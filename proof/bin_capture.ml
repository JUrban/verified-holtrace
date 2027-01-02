(* The complete 290-byte guard, including the private search routine.
   A positive answer commits every pending match to a single typed
   simultaneous substitution. Neither the nodes nor the book can change. *)
needs "../../proof/bin_capture_outer.ml";;

let ht_cp_committed = new_definition
 `ht_cp_committed es bits mask g b <=>
    ht_mb_secure g b /\
    ht_plain_replacements (ht_parity es) (ht_psymbol es) (ht_mb_sub g b) /\
    (!p t. ht_mb_match bits mask g b p t ==>
           ht_view_subst (ht_mb_sub g b) (ht_plain_view p) = ht_plain_view t)`;;

let HT_CP_COMMIT = prove
 (`!es bits mask live g b var. ht_mb_valid es bits mask live g b /\
    ht_seek_ids live g var /\ ht_mb_secure g b ==> ht_cp_committed es bits mask g b`,
  REWRITE_TAC[ht_cp_committed] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_MB_COMMIT THEN
  MAP_EVERY EXISTS_TAC [`live:int32->bool`;`var:string->ht_plain_type->int32`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_seek_ids;ht_bin_labels]);;

let HT_CP_RETURN = prove
 (`!pc stack nodes ctx work ra s u ready.
    ht_cp_space pc stack nodes ctx work /\ bytes_loaded s (word pc) ht_bin_capture_mc /\
    read (memory :> bytes64 stack) s = ra /\
    ht_bin_preserve (ht_abs_scratch stack work) s u /\ read RSP u = stack /\
    (read RIP u = word(pc+136) \/ read RIP u = word(pc+139) /\ ready)
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           (read RAX t = word 0 \/ read RAX t = word 1 /\ ready)) /\
          ht_bin_preserve (ht_abs_scratch stack work) s t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_capture_mc /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_cp_space;ht_bin_preserve;ALLPAIRS;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_CP_FAIL);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_CP_OK)] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN
  ASM_MESON_TAC[HT_MT_EXIT_FRAME]);;

let ht_bin_capture_spec =
 `!pc stack ra nodes nt ctx work st mask b es bits table limit leaf n p g var.
    ht_cp_space pc stack nodes ctx work /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;ctx;work] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_mm_mem ctx st mask b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\ ht_cp_committed es bits mask g b))
     (ht_bin_preserve (ht_abs_scratch stack work))`;;

let ht_cp_return_tac =
  MATCH_MP_TAC HT_CP_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`ctx:int64`] THEN
  ASM_REWRITE_TAC[];;

let HT_BIN_CAPTURE = prove
 (ht_bin_capture_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BIN_IDS THEN HT_BIN_HAVE HT_BIN_SEARCH_STORE THEN
  SUBGOAL_THEN
   `(!j. ht_bin_live 1 n p j ==> val j < 134217728) /\
    (!j. ht_bin_live 1 n p j ==> ~(j = word 0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];
     REWRITE_TAC[ht_bin_live] THEN GEN_TAC THEN DISCH_TAC THEN
     DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  HT_BIN_HAVE HT_CP_CONTEXT THEN ht_mt_fields THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`work:int64`;`mask:int64`;
    `ht_mb_values b`;`ht_mb_binders b`;ht_mt_pb] HT_CP_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_CP_START_FRAME)) THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `ht_abs_scratch stack work` o MATCH_MP HT_BIN_PRESERVE_ZERO) THENL
   [HT_BIN_HAVE HT_MB_MISS_ALL THEN HT_BIN_HAVE HT_CP_COMMIT THEN ht_cp_return_tac;ALL_TAC] THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC(SPECL [`ht_mb_passed b`;`u:x86state`]
    (MATCH_MP HT_CP_OUTERS th))) THEN
  REWRITE_TAC[ht_cp_count] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ht_mt_reg `ht_cp_context` (fun th -> MP_TAC(el 5 (CONJUNCTS(REWRITE_RULE[ht_cp_context] th)))) THEN
    REWRITE_TAC[ht_mm_mem] THEN MESON_TAC[];
    ASM_REWRITE_TAC[ht_cp_state];
    GEN_TAC THEN REWRITE_TAC[ht_cp_state] THEN STRIP_TAC THEN ht_cp_return_tac;
    GEN_TAC THEN REWRITE_TAC[ht_cp_state;GSYM ht_mb_secure] THEN STRIP_TAC THEN
    HT_BIN_HAVE HT_CP_COMMIT THEN ht_cp_return_tac]);;
