(* The complete 308-byte call compares live nodes. Positive answers
   certify equality of their locally nameless projections. A zero is
   inconclusive, e.g. two copies of the same constant can have distinct
   node numbers. Only the scratch reservation is writable. *)
needs "../../proof/bin_alpha_frame.ml";;

let HT_ALPHA_RETURN = prove
 (`!pc stack nodes nt work ra s u equal.
    ht_alpha_space pc stack nodes nt work /\ bytes_loaded s (word pc) ht_bin_alpha_mc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    ht_alpha_saved work s u /\
    (read RIP u = word(pc+252) \/ read RIP u = word(pc+302) /\ equal)
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           (read RAX t = word 0 \/ read RAX t = word 1 /\ equal)) /\
          ht_bin_preserve [(work,2147483648)] s t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_alpha_mc /\ read RSP u = stack /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_alpha_space;ht_alpha_saved;ht_bin_preserve;ALL;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_ALPHA_FAIL);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_ALPHA_EQUAL)] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN
  ASM_MESON_TAC[HT_ALPHA_EXIT_FRAME;ht_alpha_saved]);;

let ht_bin_alpha_spec =
 `!pc stack ra nodes nt i j work es bits table limit leaf n p g var.
    ht_alpha_space pc stack nodes nt work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;word_zx i;word_zx j;work] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/
           read RAX t = word 1 /\ ht_plain_view (g i) = ht_plain_view (g j)))
     (ht_bin_preserve [(work,2147483648)])`;;

let HT_BIN_ALPHA = prove
 (ht_bin_alpha_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_ALPHA_CONTEXT THEN HT_BIN_HAVE HT_BIN_IDS THEN HT_BIN_HAVE HT_ALPHA_ROWS THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`work:int64`;`ht_alpha_saved work s`;
    `bits:string->ht_plain_type->num`;`ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;
    `var:string->ht_plain_type->int32`;`table:int32->ht_plain_type`] HT_ALPHA_WALK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:int32->ht_plain_tm) i`;`i:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "walk" o REWRITE_RULE[ht_alpha_walk]) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_ALPHA_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `work:int64` HT_ALPHA_START_FRAME))) THEN
  USE_THEN "walk" (MATCH_MP_TAC o SPECL [`j:int32`;mk_list([],`:(string#ht_plain_type)#(string#ht_plain_type)`);
     mk_list([],`:int32#int32#int64`);`word 0:int64`;`u:x86state`]) THEN
  ASM_REWRITE_TAC[HT_ALPHA_MASK_EMPTY;ht_alpha_env_RULES;HT_ALPHA_ROOT] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;LE_0];ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `v:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_ALPHA_RETURN THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`nt:int64`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_alpha_done;ht_alpha_have;LENGTH;HT_ALPHA_POS] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_alpha_done`)) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_ALPHA_POP_EMPTY) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_alpha_context];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC HT_ALPHA_RETURN THEN
  MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`nt:int64`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ht_alpha_context]);;
