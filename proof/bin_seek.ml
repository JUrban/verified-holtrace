(* The complete call. A positive reply is conservative, including the
   capacity exit. A zero excludes every selected free variable. *)
needs "../../proof/bin_seek_frame.ml";;

let HT_SEEK_RETURN = prove
 (`!pc stack nodes work ra s u clear.
    ht_seek_space pc stack nodes work /\ bytes_loaded s (word pc) ht_bin_seek_mc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    ht_seek_saved work s u /\
    (read RIP u = word(pc+136) \/ read RIP u = word(pc+142) /\ clear)
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           (read RAX t = word 1 \/ read RAX t = word 0 /\ clear)) /\
          ht_seek_frame work s t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_seek_mc /\ read RSP u = stack /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_seek_space;ALL;ht_seek_saved;ht_seek_frame;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_SEEK_FOUND);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_SEEK_ABSENT)] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SEEK_FRAME_JOIN THEN EXISTS_TAC `u:x86state` THEN
  ASM_MESON_TAC[HT_SEEK_EXIT_FRAME;ht_seek_saved]);;

let ht_bin_seek_spec =
 `!pc stack ra nodes i mask skip want work bits live g var.
    ht_seek_space pc stack nodes work /\ live i /\
    ht_seek_ids live g var /\ (!j. live j ==> val j < 134217728)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;word_zx i;mask;word_zx skip;word_zx want;work] s /\
          ht_seek_store nodes bits live g var s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 1 \/
           read RAX s = word 0 /\
           ht_seek_clear (ht_seek_query bits var mask skip want) var [] (g i)))
     (ht_seek_frame work)`;;

let HT_BIN_SEEK = prove
 (ht_bin_seek_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_seek_context pc nodes mask skip want work (ht_seek_saved work s)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SEEK_CONTEXT THEN EXISTS_TAC `stack:int64` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`mask:int64`;`skip:int32`;`want:int32`;
    `work:int64`;`ht_seek_saved work s`;`bits:string->ht_plain_type->num`;`live:int32->bool`;
    `g:int32->ht_plain_tm`;`var:string->ht_plain_type->int32`] HT_SEEK_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SEEK_STORE THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`stack:int64`;`work:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:int32->ht_plain_tm) i`;`i:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "walk" o REWRITE_RULE[ht_seek_walk]) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_SEEK_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `work:int64` HT_SEEK_START_FRAME))) THEN
  USE_THEN "walk" (MATCH_MP_TAC o SPECL [`[]:int32 list`;`u:x86state`]) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_seek_at;ht_seek_have;ht_seek_path;LENGTH;LE_0];ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `v:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_SEEK_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_done;ht_seek_have;LENGTH] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_seek_done`)) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_SEEK_POP_EMPTY) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_seek_context];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEEK_RETURN THEN
  MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_seek_context]);;
