(* The free-leaf service returns to the general walk with a monotone
   assignment and the candidate-side exclusion needed at that depth. *)
needs "../../proof/bin_leaf_enter.ml";;

let ht_bin_leaf_spec =
 `!pc stack ra nodes nt base ctx work es bits table limit leaf n p g var st mask b i j path env.
    ht_lf_space pc stack nodes nt base ctx work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
    ht_alpha_env g var path env /\ ht_ex_live (ht_bin_live 1 n p) path /\ LENGTH path <= 134217728
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;word_zx (ht_seek_mark i);word_zx (ht_seek_mark j);
                       base;ht_alpha_pos(LENGTH path)] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_lf_header base ctx work s /\ ht_mm_mem ctx st mask b s /\ ht_alpha_path base path s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ht_lf_answer ctx st es bits mask (ht_bin_live 1 n p) g b i j env (read RAX t) t)
     (ht_bin_preserve (ht_lf_writes stack ctx work))`;;

let HT_LF_RESTORE = prove
 (`!pc stack ra nodes nt base ctx work s u.
    ht_lf_space pc stack nodes nt base ctx work /\
    bytes_loaded s (word pc) ht_bin_leaf_mc /\ read (memory :> bytes64 stack) s = ra /\
    ht_bin_preserve (ht_lf_writes stack ctx work) s u
    ==> bytes_loaded u (word pc) ht_bin_leaf_mc /\ read (memory :> bytes64 stack) u = ra`,
  REWRITE_TAC[ht_lf_space;ALLPAIRS;ht_bin_preserve;bytes_loaded;bytelist;
              bytes64;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BIN_LEAF = prove
 (ht_bin_leaf_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_LF_UNMARK) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_LF_UNMARK_KEEP)) THEN
  SUBGOAL_THEN
   `ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LF_STATE THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`[]:(int64#num)list`] THEN
    ASM_REWRITE_TAC[ht_lf_state;ht_lf_sub;ALL] THEN SIMP_TAC[ht_bin_preserve];ALL_TAC] THEN
  SUBGOAL_THEN `ht_mm_mem ctx st mask b t /\ ht_alpha_path base path t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC HT_MM_MEM_KEEP;MATCH_MP_TAC HT_EX_PATH] THEN
    MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_lf_args @ ht_lf_theory @ [`s:x86state`] @ ht_lf_match_args @
    [mk_var("path",ht_alpha_list);`env:((string#ht_plain_type)#(string#ht_plain_type))list`;
     `t:x86state`]) HT_LF_ENTER) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_lf_called;ht_lf_answer] THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_LF_RESTORE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read RAX u`] HT_LF_RETURN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_LF_RETURN_KEEP)) THEN
  HT_BIN_HAVE HT_LF_RESULT THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_lf_answer] THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
  EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
