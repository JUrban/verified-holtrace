(* The candidate is checked before any assignment, including an identity
   assignment. A later successful comparison carries this fact unchanged. *)
needs "../../proof/bin_leaf_match.ml";;

let ht_lf_answer = new_definition
 `ht_lf_answer ctx st es bits mask live g b i j (env:((string#ht_plain_type)#(string#ht_plain_type))list) r u <=>
    ht_lf_result ctx st es bits mask live g b i j r u /\
    (r = word 1 ==> !y a. MEM (y,a) (MAP SND env) ==> ~ht_view_free y a (ht_plain_view (g j)))`;;

let HT_LF_ENTER = prove
 (`!pc stack nodes nt base ctx work es bits table limit leaf n p g var s
    st mask b i j path env t goal.
    ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\ ht_mm_mem ctx st mask b t /\
    ht_alpha_env g var path env /\ ht_ex_live (ht_bin_live 1 n p) path /\
    ht_alpha_path base path t /\ LENGTH path <= 134217728 /\
    read RIP t = word(pc+12) /\ read RSP t = stack /\
    C_ARGUMENTS [nodes;nt;word_zx i;word_zx j;base;ht_alpha_pos(LENGTH path)] t /\
    (!u. ht_bin_preserve (ht_lf_writes stack ctx work) s u /\
         ht_lf_called stack pc (read RAX u) u /\
         ht_lf_answer ctx st es bits mask (ht_bin_live 1 n p) g b i j env (read RAX u) u
         ==> eventually x86 goal u)
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_lf_context `t:x86state` THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;
    `i:int32`;`j:int32`;`work:int64`;ht_alpha_depth] HT_LF_EXCLUDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ht_mt_reg `ht_lf_header` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_header]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_LF_EXCLUDE_KEEP)) THEN
  ht_lf_next `t:x86state` `u:x86state` THEN ht_lf_book `t:x86state` `u:x86state` THEN
  HT_BIN_HAVE HT_EX_PATH THEN ht_lf_parts `u:x86state` THEN
  MP_TAC (SPECL ([`pc+147`;`word_sub stack (word 48):int64`;`word(pc+32):int64`;
    `nodes:int64`;`nt:int64`;`j:int32`;`work:int64`;`base:int64`;
    mk_var("path",ht_alpha_list);`env:((string#ht_plain_type)#(string#ht_plain_type))list`] @
    ht_lf_theory) HT_BIN_EXCLUDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN REWRITE_TAC[ht_lf_rsp] THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clear"))) ASSUME_TAC) THEN
  ht_lf_next `u:x86state` `w:x86state` THEN ht_lf_book `u:x86state` `w:x86state` THEN
  ht_lf_saved_tac `u:x86state` `w:x86state` THEN
  REMOVE_THEN "clear" STRIP_ASSUME_TAC THENL
   [HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`word_sub stack (word 40):int64`] HT_LF_ZERO) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `q:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (ASSUME_TAC o MATCH_MP HT_LF_FLAG_KEEP)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ht_lf_answer;ht_lf_result;ht_lf_called;GSYM WORD_NE_10] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `w:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL (ht_lf_args @ ht_lf_theory @ [`s:x86state`] @ ht_lf_match_args @
        [`w:x86state`;`goal:x86state->bool`]) HT_LF_COMPARE) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ht_lf_answer]]);;
