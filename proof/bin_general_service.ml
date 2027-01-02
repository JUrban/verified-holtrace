(* Discharge the general traversal's sole external step using the
   embedded leaf theorem, including both the reject and resume paths. *)
needs "../../proof/bin_general_rows.ml";;

let ht_gg_last = `ht_lf_writes (word_sub stack (word 48)) ctx work`;;

let ht_gg_lend t ws =
  MATCH_MP_TAC HT_GG_LEND THEN MAP_EVERY EXISTS_TAC [t;ws] THEN ASM_REWRITE_TAC[];;

let HT_GG_SERVICE = prove
 (`!pc stack nodes nt base ctx work e st es bits active table limit leaf n p g var.
    ht_gg_space pc stack nodes nt base ctx work /\
    bytes_loaded e (word pc) ht_bin_general_mc /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt e) /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_lf_header base ctx work e
    ==> ht_gg_service pc (ht_gg_kept stack nodes nt base ctx work e)
          (ht_gg_run stack nodes nt base ctx work e st es bits active (ht_bin_live 1 n p) g)
          base bits active (ht_bin_live 1 n p) g var`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_gg_service] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_alpha_have` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_alpha_have;ht_gg_run;ht_gg_kept]) THEN
  HT_BIN_HAVE HT_GG_AREAS THEN HT_BIN_HAVE HT_GG_MEMORY THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;
    `word_zx (ht_seek_mark i):int64`;`word_zx (ht_seek_mark j):int64`;ht_alpha_depth;
    `mask:int64`] HT_GG_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[C_ARGUMENTS];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_GG_CALL_KEEP)) THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_gg_writes stack base ctx work) e u` ASSUME_TAC THENL
   [ht_gg_lend `s:x86state` `[(word_sub stack (word 48):int64,48)]`;ALL_TAC] THEN
  HT_BIN_HAVE HT_GG_MEMORY THEN HT_BIN_HAVE HT_EX_PATH THEN HT_BIN_HAVE HT_MM_MEM_KEEP THEN
  MP_TAC(SPECL ([`pc+336`;`word_sub stack (word 48):int64`;`word(pc+321):int64`;
    `nodes:int64`;`nt:int64`;`base:int64`;`ctx:int64`;`work:int64`] @ ht_lf_theory @
    [`st:int32`;`active:int64`;`b:ht_match_book`;`i:int32`;`j:int32`;
     mk_var("path",ht_alpha_list);mk_var("env",ht_alpha_pairs)]) HT_BIN_LEAF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[HT_GG_PARTS];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_lf_rsp] THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result"))) ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_gg_writes stack base ctx work) e v` ASSUME_TAC THENL
   [ht_gg_lend `u:x86state` ht_gg_last;ALL_TAC] THEN
  HT_BIN_HAVE HT_GG_MEMORY THEN HT_BIN_HAVE HT_GG_SAVED THEN HT_BIN_HAVE HT_EX_PATH THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;
      ht_alpha_depth;`mask:int64`;`read RAX v`] HT_GG_BACK) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_GG_BACK_KEEP)) THEN
  SUBGOAL_THEN `ht_gg_kept stack nodes nt base ctx work e w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_gg_kept] THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
    EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "result" (MP_TAC o REWRITE_RULE[ht_lf_answer;ht_lf_result]) THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `w:x86state`) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `c:ht_match_book`) THEN
    ASM_REWRITE_TAC[ht_alpha_done;ht_alpha_have;ht_gg_run;WORD_NE_10] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC
       [`[]:(int64#num)list`;`v:x86state`] THEN ASM_REWRITE_TAC[ALL];
      MATCH_MP_TAC HT_EX_PATH THEN MAP_EVERY EXISTS_TAC
       [`[]:(int64#num)list`;`v:x86state`] THEN ASM_REWRITE_TAC[ALL];
      ASM_MESON_TAC[]]]);;
