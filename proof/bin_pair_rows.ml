(* The instruction checks the variable tag and equal type IDs. The
   rows then justify a typed substitution, including for repeated keys. *)
needs "../../proof/bin_pair_update.ml";;

let HT_BP_VALID = prove
 (`!es bits mask live g b i j fx fy table tx leaf child u v.
    ht_mb_valid es bits mask live g b /\ ht_bin_varleaf leaf /\
    live i /\ live j /\ ~(j = word 0) /\
    ht_bin_shape leaf child i (g i) u v tx fx /\ word_ushr u 29 = word 1 /\
    ht_bin_term es bits table (g i) tx fx /\ ht_bin_term es bits table (g j) tx fy
    ==> ht_mb_valid es bits (word_or mask fx) live g (ht_mb_set b i j fy)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BIN_VARLEAF THEN
  SUBGOAL_THEN `a = (table:int32->ht_plain_type) tx` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[HT_BIN_BINDER_TYPE];ALL_TAC] THEN
  MATCH_MP_TAC HT_MB_VALID_SET THEN MAP_EVERY EXISTS_TAC [`name:string`;`(table:int32->ht_plain_type) tx`] THEN
  ASM_SIMP_TAC[HT_BP_WIDEN;BIT_WORD_OR_ALT] THEN ASM_MESON_TAC[HT_BIN_VARIABLE_BIT;ht_bin_term]);;

let HT_BP_ROWS = prove
 (`!nodes nt ctx n p es bits table limit leaf g b mask st i j s.
    ht_bin_graph es bits table limit leaf (val (n:int32)) (val (p:int32)) g (ht_bin_rows nodes nt s) /\
    ht_bin_varleaf leaf /\ ht_mm_mem ctx st mask b s /\
    ht_mb_valid es bits mask (ht_bin_live 1 (val (n:int32)) (val (p:int32))) g b /\
    ht_bp_live n p i /\ ht_bp_live n p j /\
    word_ushr (read (memory :> bytes32 (ht_bin_slot nodes i 0)) s) 29 = word 1 /\
    read (memory :> bytes32 (ht_bin_index nt i)) s =
    read (memory :> bytes32 (ht_bin_index nt j)) s /\
    val (word(LENGTH(ht_mb_bound b)):int32) < 65536
    ==> val i < 134217728 /\ val j < 134217728 /\ ~(j = word 0) /\
        LENGTH(ht_mb_bound b) < 65536 /\
        ht_mb_valid es bits (word_or mask (read (memory :> bytes64 (ht_bin_slot nodes i 8)) s))
          (ht_bin_live 1 (val (n:int32)) (val (p:int32))) g
          (ht_mb_set b i j (read (memory :> bytes64 (ht_bin_slot nodes j 8)) s))`,
  REWRITE_TAC[ht_bin_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bin_live 1 (val (n:int32)) (val (p:int32)) i /\ ht_bin_live 1 (val (n:int32)) (val (p:int32)) j /\
    ~(j = word 0) /\ LENGTH(ht_mb_bound b) < 65536` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_BP_LIVE] THEN ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ht_bp_live];UNDISCH_TAC `val (word(LENGTH(ht_mb_bound b)):int32) < 65536` THEN ASM_SIMP_TAC[HT_MM_LENGTH]];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_BIN_LIVE];ASM_MESON_TAC[HT_BIN_LIVE];ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let row i = MATCH_MP th (ASSUME i) in
    MP_TAC(row `ht_bin_live 1 (val (n:int32)) (val (p:int32)) i`) THEN MP_TAC(row `ht_bin_live 1 (val (n:int32)) (val (p:int32)) j`)) THEN
  REWRITE_TAC[ht_bin_rows;ht_bin_node] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_BP_VALID THEN
  MAP_EVERY EXISTS_TAC [`table:int32->ht_plain_type`;`read (memory :> bytes32 (ht_bin_index nt i)) s`;
    `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
    `ht_bin_child (val (n:int32)) (val (p:int32)) g i`;`read (memory :> bytes32 (ht_bin_slot nodes i 0)) s`;
    `read (memory :> bytes32 (ht_bin_slot nodes i 4)) s`] THEN ASM_MESON_TAC[]);;
