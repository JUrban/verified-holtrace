(* A successful return rules out exclude of any variable of the
   candidate by its surrounding abstractions. *)
needs "../../proof/bin_exclude_walk.ml";;

let HT_EX_RETURN = prove
 (`!pc stack nodes work ra s u ready.
    ht_ex_space pc stack nodes work /\ bytes_loaded s (word pc) ht_bin_exclude_mc /\
    read (memory :> bytes64 stack) s = ra /\
    ht_bin_preserve (ht_abs_scratch stack work) s u /\ read RSP u = stack /\
    (read RIP u = word(pc+69) \/ read RIP u = word(pc+72) /\ ready)
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           (read RAX t = word 0 \/ read RAX t = word 1 /\ ready)) /\
          ht_bin_preserve (ht_abs_scratch stack work) s t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_exclude_mc /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_ex_space;ht_bin_preserve;ALLPAIRS;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_EX_FAIL);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_EX_OK)] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN
  ASM_MESON_TAC[HT_MT_EXIT_FRAME]);;

let HT_EX_START_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;R9;R10;R11] ,, MAYCHANGE [events]) s t
    ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\
        read RSI t = read RSI s /\ ht_bin_preserve [] s t`,
  HT_BIN_PRESERVE_TAC);;

let ht_bin_exclude_spec =
 `!pc stack ra nodes nt v work base path env es bits table limit leaf n p g var.
    ht_ex_space pc stack nodes work /\
    ALL (nonoverlapping (base,2147483648)) (ht_abs_scratch stack work) /\
    ht_bin_live 1 n p v /\ ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_alpha_env g var path env /\ ht_ex_live (ht_bin_live 1 n p) path /\ LENGTH path <= 134217728
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;word_zx v;work;ht_alpha_pos(LENGTH path);base] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_alpha_path base path s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\
           (!y a. MEM (y,a) (MAP SND env) ==> ~ht_view_free y a (ht_plain_view (g v)))))
     (ht_bin_preserve (ht_abs_scratch stack work))`;;

let ht_ex_return_tac =
  MATCH_MP_TAC HT_EX_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`] THEN
  ASM_REWRITE_TAC[];;

let HT_BIN_EXCLUDE = prove
 (ht_bin_exclude_spec,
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
  HT_BIN_HAVE HT_EX_CONTEXT THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`work:int64`;`base:int64`;ht_alpha_depth] HT_EX_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_EX_START_FRAME)) THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `ht_abs_scratch stack work` o MATCH_MP HT_BIN_PRESERVE_ZERO) THEN
  HT_BIN_HAVE HT_EX_PATH THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC(SPECL [mk_var("path",ht_alpha_list);`u:x86state`]
    (MATCH_MP HT_EX_WALK th))) THEN
  ASM_REWRITE_TAC[ht_cp_state] THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ht_ex_return_tac;
    GEN_TAC THEN STRIP_TAC THEN ht_ex_return_tac THEN ASM_MESON_TAC[HT_EX_SAFE]]);;
