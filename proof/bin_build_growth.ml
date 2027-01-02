(* The result of a left child can introduce new nodes and assignments.
   Its comparison must survive the construction of the right child. *)
needs "../../proof/bin_build_result.ml";;

let ht_bb_growth = new_definition
 `ht_bb_growth live (g:int32->ht_plain_tm) next h <=>
    !i. live i ==> next i /\ h i = g i`;;

let HT_BB_GROWTH = prove
 (`(!live g. ht_bb_growth live g live g) /\
   (!live g next h final f.
      ht_bb_growth live g next h /\ ht_bb_growth next h final f ==> ht_bb_growth live g final f) /\
   (!n p g z n' p' t. ht_bin_fresh 1 n p z n' p' ==>
     ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') (ht_bin_add g z t))`,
  REWRITE_TAC[ht_bb_growth] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];REWRITE_TAC[ht_bin_add] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[HT_BIN_FRESH]]);;

let HT_BB_IDS = prove
 (`!es bits mask live g b next h.
    ht_mb_valid es bits mask live g b /\ ht_bb_growth live g next h ==>
    (!i. ~(ht_mb_map b i = word 0) ==>
      next i /\ next (ht_mb_map b i) /\ h i = g i /\ h (ht_mb_map b i) = g (ht_mb_map b i)) /\
    (!i. MEM i (ht_mb_passed b) ==> next i /\ h i = g i)`,
  REWRITE_TAC[ht_mb_valid;ht_bb_growth] THEN MESON_TAC[]);;

let HT_BB_VALID = prove
 (`!es bits mask live g b next h.
    ht_mb_valid es bits mask live g b /\ ht_bb_growth live g next h
    ==> ht_mb_valid es bits mask next h b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_IDS THEN
  ht_mt_reg `ht_mb_valid` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mb_valid]) THEN
  ASM_REWRITE_TAC[ht_mb_valid] THEN CONJ_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `~(ht_mb_map b i = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let HT_BB_GRAPH_FIXED = prove
 (`!es bits mask live g b next h.
    ht_mb_valid es bits mask live g b /\ ht_bb_growth live g next h
    ==> ht_mb_fixed h b = ht_mb_fixed g b /\ ht_mb_scope h b = ht_mb_scope g b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_IDS THEN
  REWRITE_TAC[ht_mb_fixed;ht_mb_scope;EXTENSION;IN_ELIM_THM] THEN
  CONJ_TAC THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `i:int32` THEN ASM_MESON_TAC[];
    EXISTS_TAC `i:int32` THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_BB_LATER = prove
 (`!es bits mask live g b next h c p t.
    ht_mb_valid es bits mask live g b /\ ht_bb_growth live g next h /\ ht_mb_extends b c /\
    ht_bb_result es bits mask g b p t ==> ht_bb_result es bits mask h c p t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_GRAPH_FIXED THEN
  ht_mt_reg `ht_bb_result` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_result]) THEN
  ASM_REWRITE_TAC[ht_bb_result] THEN MATCH_MP_TAC HT_MB_EXTEND THEN
  EXISTS_TAC `b:ht_match_book` THEN ASM_REWRITE_TAC[ht_mb_match] THEN ASM_MESON_TAC[ht_mb_match]);;

let HT_BB_CHILD = prove
 (`!n p n' p' g h i z t.
    ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') h /\
    ht_bin_child n p g z i t ==> ht_bin_child n' p' h z i t`,
  REWRITE_TAC[ht_bb_growth;ht_bin_child] THEN MESON_TAC[]);;
