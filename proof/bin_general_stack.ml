(* The shared control paths have the same interfaces as in alpha
   comparison, with the longer code region protected at every write. *)
needs "../../proof/bin_general_code.ml";;

let ht_gg_context = new_definition
 `ht_gg_context pc nodes nt work K <=>
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_general_mc /\
       read RDI s = nodes /\ read RSI s = nt /\ read R8 s = work) /\
    (!s t. K s /\ ht_alpha_regs s t ==> K t) /\
    (!k s t. k < 134217728 /\ K s /\ ht_alpha_push work (ht_alpha_pos k) s t ==> K t) /\
    (!k. k < 134217728 ==>
       nonoverlapping (word pc,LENGTH ht_bin_general_mc) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
       (!i:int32. val i < 134217728 ==>
          nonoverlapping (ht_bin_slot nodes i 4,4) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
          nonoverlapping (ht_bin_slot nodes i 8,8) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
          nonoverlapping (ht_bin_index nt i,4) (ht_alpha_slot work (ht_alpha_pos k) 0,16)))`;;

let ht_gg_lift th =
  subst [`ht_gg_context`,`ht_alpha_context`] (ht_gg_block th);;

let HT_GG_HAVE = prove
 (ht_gg_lift HT_ALPHA_HAVE,
  REWRITE_TAC[ht_gg_context;ht_alpha_have] THEN MESON_TAC[HT_ALPHA_PATH_SAME]);;

let HT_GG_POP = prove
 (ht_gg_lift HT_ALPHA_POP,
  REWRITE_TAC[ht_gg_context;ht_alpha_done;ht_alpha_at;ht_alpha_have;
              ht_alpha_path;HT_ALPHA_POS;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(path:(int32#int32#int64)list) <= 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`work:int64`;ht_alpha_depth;`a:int32`;`b:int32`;`mask:int64`;
    `read (memory :> bytes64
       (ht_alpha_slot work (ht_alpha_pos (LENGTH(path:(int32#int32#int64)list))) 8)) s`]
    HT_GG_POP_ONE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_ALPHA_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN ASM_CASES_TAC `bit 31 (a:int32)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_PATH_SAME]);;

let HT_GG_K = prove
 (ht_gg_lift HT_ALPHA_K,
  REWRITE_TAC[ht_gg_context;ht_alpha_have] THEN MESON_TAC[]);;

let HT_GG_K_STEP = prove
 (ht_gg_lift HT_ALPHA_K_STEP,
  REWRITE_TAC[ht_gg_context] THEN MESON_TAC[]);;

let HT_GG_BEGIN = prove
 (ht_gg_lift HT_ALPHA_BEGIN,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_alpha_at] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "skip") (LABEL_TAC "test")))) THEN
  HT_BIN_HAVE HT_GG_K THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`i:int32`;`j:int32`;`flags:int64`;
                           `mask:int64`;ht_alpha_depth] HT_GG_TEST) THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_GG_HAVE THENL
   [REMOVE_THEN "skip" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_done];
    REMOVE_THEN "test" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_in]]);;

let HT_GG_AFTER_PUSH = prove
 (ht_gg_lift HT_ALPHA_AFTER_PUSH,
  REWRITE_TAC[ht_gg_context;ht_alpha_have] THEN
  MESON_TAC[HT_ALPHA_PATH_BELOW;LE_REFL]);;

let HT_GG_ROOM = prove
 (ht_gg_lift HT_ALPHA_ROOM,
  REWRITE_TAC[ht_gg_context] THEN MESON_TAC[]);;

let HT_GG_SAVE_APP = prove
 (ht_gg_lift HT_ALPHA_SAVE_APP,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_branch] THEN STRIP_TAC THEN HT_BIN_HAVE HT_GG_K THEN
  HT_BIN_HAVE HT_GG_ROOM THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`work:int64`;`i:int32`;`j:int32`;
    `word_or l (word 1610612736):int32`;`word_or r (word 1610612736):int32`;
    `x:int32`;`y:int32`;`mask:int64`;ht_alpha_depth] HT_GG_PUSH_APP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALL];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[HT_SEEK_MARK];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_GG_AFTER_PUSH THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;
    HT_SEEK_MARK;ARITH_RULE `n < k ==> SUC n <= k`]);;

let HT_GG_SAVE_BIND = prove
 (ht_gg_lift HT_ALPHA_SAVE_BIND,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_branch;CONJUNCT1 HT_SEEK_MARK] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_GG_K THEN HT_BIN_HAVE HT_GG_ROOM THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`work:int64`;`i:int32`;`j:int32`;
    `ht_seek_mark l`;`ht_seek_mark r`;`x:int32`;`y:int32`;`a:int64`;`b:int64`;
    `tx:int32`;`ty:int32`;`mask:int64`;ht_alpha_depth] HT_GG_PUSH_BIND) THEN
  ASM_SIMP_TAC[HT_SEEK_MARK;ALL] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_GG_AFTER_PUSH THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;
       HT_SEEK_MARK;ARITH_RULE `n < k ==> SUC n <= k`];ASM_MESON_TAC[]]);;
