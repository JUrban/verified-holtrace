(* The abstract term assigned to each live node must agree with the
   actual fields at that address. The leaf catalogue ties variable IDs to
   the variable table, and constants to their names. Composite nodes
   expose both children and enforce the lifetime rule on both links. *)
needs "../../proof/bin_area.ml";;

let ht_bin_shape = new_definition
 `ht_bin_shape leaf child (i:int32) t (u:int32) (v:int32) (k:int32) (w:int64) <=>
    leaf i t u v k w \/
    (?x f a. u = word_or x (word 0x60000000) /\ t = HAppM f a /\
             child x f /\ child v a) \/
    (?x n b a. u = word_or x (word 0x80000000) /\ t = HAbsM (ht_user n) b a /\
               child x (HVarM (ht_user n) b) /\ child v a)`;;

let HT_BIN_SHAPE_MONO = prove
 (`!leaf child next i t u v k w.
    ht_bin_shape leaf child i t u v k w /\
    (!j a. child j a ==> next j a)
    ==> ht_bin_shape leaf next i t u v k w`,
  REWRITE_TAC[ht_bin_shape] THEN MESON_TAC[]);;

let ht_bin_graph = new_definition
 `ht_bin_graph es bits ty limit leaf n p g rows <=>
    ht_bin_bounds 1 n p /\
    !i. ht_bin_live 1 n p i ==>
       ?u v k w. rows i u v k w /\ val k < limit /\
          ht_bin_term es bits ty (g i) k w /\
          ht_bin_shape leaf (ht_bin_child n p g i) i (g i) u v k w`;;

let ht_bin_rows = new_definition
 `ht_bin_rows nodes nt s i u v k w <=> ht_bin_node nodes nt i u v k w s`;;

let HT_BIN_GRAPH_EMPTY = prove
 (`!es bits ty limit leaf g rows.
     ht_bin_graph es bits ty limit leaf 1 4194304 g rows`,
  REWRITE_TAC[ht_bin_graph;ht_bin_bounds;ht_bin_live;LET_ANTISYM;ARITH]);;

let HT_BIN_GRAPH_RESET = prove
 (`!es bits ty limit leaf n p g rows.
     ht_bin_graph es bits ty limit leaf n p g rows ==>
     ht_bin_graph es bits ty limit leaf 1 p g rows`,
  REWRITE_TAC[ht_bin_graph] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "entry")) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_RESET) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "entry" (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_SHAPE_MONO THEN
  EXISTS_TAC `ht_bin_child n p g i` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_CHILD_RESET]);;

let HT_BIN_GRAPH_ADD = prove
 (`!es bits ty limit leaf n p g rows i t u v k w n' p' rows'.
     ht_bin_graph es bits ty limit leaf n p g rows /\
     ht_bin_fresh 1 n p i n' p' /\
     rows' i u v k w /\ val k < limit /\ ht_bin_term es bits ty t k w /\
     ht_bin_shape leaf (ht_bin_child n p g i) i t u v k w /\
     (!j a b c d. ht_bin_live 1 n p j /\ rows j a b c d ==> rows' j a b c d)
     ==> ht_bin_graph es bits ty limit leaf n' p' (ht_bin_add g i t) rows'`,
  REWRITE_TAC[ht_bin_graph] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "entry"))
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int32` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`u:int32`;`v:int32`;`k:int32`;`w:int64`] THEN
    ASM_REWRITE_TAC[ht_bin_add] THEN MATCH_MP_TAC HT_BIN_SHAPE_MONO THEN
    EXISTS_TAC `ht_bin_child n p g i` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_BIN_CHILD_ADD];
    USE_THEN "entry" (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
    SUBGOAL_THEN `ht_bin_add g i t j = (g:int32->ht_plain_tm) j` SUBST1_TAC THENL
     [REWRITE_TAC[ht_bin_add] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC HT_BIN_SHAPE_MONO THEN
      EXISTS_TAC `ht_bin_child n p g j` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[HT_BIN_CHILD_ADD]]]);;
