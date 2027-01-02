(* The general term matcher needs no retry code. It either returns
   zero or provides a comparison for every permitted completion, with
   the same free-variable guarantee as a successful fast match. *)
needs "../../proof/bin_general_service.ml";;

let HT_GG_RETURN = prove
 (`!pc stack nodes nt base ctx work ra e u st es bits active live g b i j.
    ht_gg_space pc stack nodes nt base ctx work /\
    bytes_loaded e (word pc) ht_bin_general_mc /\ read (memory :> bytes64 stack) e = ra /\
    ht_gg_kept stack nodes nt base ctx work e u /\
    (read RIP u = word(pc+252) \/ read RIP u = word(pc+302) /\
       ht_lf_result ctx st es bits active live g b i j (word 1) u)
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           ht_lf_result ctx st es bits active live g b i j (read RAX t) t) /\
          ht_bin_preserve (ht_gg_writes stack base ctx work) e t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ht_mt_reg `ht_gg_kept` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_gg_kept]) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_general_mc /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_gg_space;ht_bin_preserve;ALLPAIRS;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_GG_FAIL);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_GG_EQUAL)] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_ALPHA_EXIT_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC HT_LF_RESULT THEN EXISTS_TAC `u:x86state` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_lf_result];
    MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]));;

let ht_bin_general_spec =
 `!pc stack ra nodes nt i j base ctx work st active b es bits table limit leaf n p g var.
    ht_gg_space pc stack nodes nt base ctx work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_mb_valid es bits active (ht_bin_live 1 n p) g b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_general_mc /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;word_zx i;word_zx j;base;active] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_lf_header base ctx work s /\ ht_mm_mem ctx st active b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ht_lf_result ctx st es bits active (ht_bin_live 1 n p) g b i j (read RAX t) t)
     (ht_bin_preserve (ht_gg_writes stack base ctx work))`;;

let ht_gg_ret =
  MATCH_MP_TAC HT_GG_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`nt:int64`] THEN
  ASM_REWRITE_TAC[];;

let HT_BIN_GENERAL = prove
 (ht_bin_general_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `e:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_BIN_IDS THEN
  MP_TAC(SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`base:int64`;
    `ht_gg_kept stack nodes nt base ctx work e`;
    `ht_gg_run stack nodes nt base ctx work e st es bits active (ht_bin_live 1 n p) g`;
    `bits:string->ht_plain_type->num`;`active:int64`;`ht_bin_live 1 n p`;
    `g:int32->ht_plain_tm`;`var:string->ht_plain_type->int32`;`table:int32->ht_plain_type`] HT_GG_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_GG_CONTEXT THEN ASM_REWRITE_TAC[];
      SIMP_TAC[ht_gg_run];
      ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];
      MATCH_MP_TAC HT_GG_ROWS THEN MAP_EVERY EXISTS_TAC
       [`pc:num`;`limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_GG_SERVICE THEN MAP_EVERY EXISTS_TAC
       [`table:int32->ht_plain_type`;`limit:num`;
        `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:int32->ht_plain_tm) i`;`i:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "walk" o REWRITE_RULE[ht_gg_walk]) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`active:int64`] HT_GG_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `base:int64` HT_ALPHA_START_FRAME))) THEN
  SUBGOAL_THEN
   `ht_gg_run stack nodes nt base ctx work e st es bits active (ht_bin_live 1 n p) g b u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GG_PUSH_FRAME THEN EXISTS_TAC `e:x86state` THEN
    ht_mt_reg `ht_gg_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_gg_space]) THEN
    ASM_REWRITE_TAC[ht_gg_run;ht_gg_kept] THEN SIMP_TAC[ht_bin_preserve];ALL_TAC] THEN
  USE_THEN "walk" (MATCH_MP_TAC o SPECL [`b:ht_match_book`;`j:int32`;
     mk_list([],`:(string#ht_plain_type)#(string#ht_plain_type)`);
     mk_list([],`:int32#int32#int64`);`active:int64`;`u:x86state`]) THEN
  ASM_REWRITE_TAC[HT_GG_MASK;ht_alpha_env_RULES;ht_ex_live;ALL;HT_GG_ROOT] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;LE_0];ALL_TAC] THEN
  CONJ_TAC THENL [GEN_TAC THEN STRIP_TAC THEN ht_gg_ret;ALL_TAC] THEN
  X_GEN_TAC `c:ht_match_book` THEN X_GEN_TAC `v:x86state` THEN
  REWRITE_TAC[ht_alpha_done;ht_alpha_have;LENGTH;HT_ALPHA_POS] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;`ctx:int64`;
     `work:int64`;`e:x86state`;`st:int32`;`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;
     `active:int64`;`ht_bin_live 1 n p`;`g:int32->ht_plain_tm`] HT_GG_CONTEXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(ASSUME_TAC o SPEC `c:ht_match_book`)] THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_GG_POP_EMPTY) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_gg_context];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_GG_K_STEP THEN
  ht_gg_ret THEN CONJ_TAC THENL [ASM_MESON_TAC[ht_gg_run];ALL_TAC] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[ht_lf_result] THEN
  DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_gg_run]);;
