(* The same two tag inversions serve the other rule handlers. The
   only special name needed here is name 1 for primitive equality. *)
needs "../../proof/bin_decompose_code.ml";;

let ht_dn_head = new_definition
 `ht_dn_head nodes s i = read (memory :> bytes32 (ht_bin_slot nodes i 0)) s`;;
let ht_dn_left = new_definition
 `ht_dn_left nodes s i = ht_seek_low (ht_dn_head nodes s i)`;;
let ht_dn_right = new_definition
 `ht_dn_right nodes s i = read (memory :> bytes32 (ht_bin_slot nodes i 4)) s`;;

let ht_dc_eqleaf = new_definition
 `ht_dc_eqleaf leaf <=>
    !i t v k f. leaf (i:int32) t (word 1073741825:int32) (v:int32) (k:int32) (f:int64)
                  ==> ?a. t = HEqM a`;;

let HT_DN_TAG = prove
 (`!u:int32. val u < 1610612736 ==> val (word_ushr u 29) < 3`,
  REWRITE_TAC[VAL_WORD_USHR] THEN ARITH_TAC);;

let HT_DN_APP = prove
 (`!es bits table limit leaf n p g nodes nt s i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_bin_live 1 n p i /\ word_ushr (ht_dn_head nodes s i) 29 = word 3
    ==> ht_bin_live 1 n p (ht_dn_left nodes s i) /\ ht_bin_live 1 n p (ht_dn_right nodes s i) /\
        g i = HAppM (g (ht_dn_left nodes s i)) (g (ht_dn_right nodes s i))`,
  REWRITE_TAC[ht_dn_left;ht_dn_head;ht_dn_right;ht_bin_graph;ht_bin_leaves] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REWRITE_TAC[ht_bin_rows;ht_bin_node;ht_bin_shape;ht_bin_child] THEN
  DISCH_THEN STRIP_ASSUME_TAC THENL
   [(SUBGOAL_THEN `val(u:int32) < 1610612736` ASSUME_TAC THENL
     [ASM_MESON_TAC[];HT_BIN_HAVE HT_DN_TAG]) THEN
    SUBGOAL_THEN `word_ushr (u:int32) 29 = word 3` ASSUME_TAC THENL
     [ASM_MESON_TAC[];RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_ushr (u:int32) 29 = word 3`;VAL_WORD;
        DIMINDEX_32]) THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `val(x:int32) < 134217728` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_BIN_LIVE];ASM_SIMP_TAC[HT_SEEK_MARK]];
    SUBGOAL_THEN `word_ushr (word_or (x:int32) (word 2147483648)) 29 = word 3` MP_TAC THENL
     [ASM_MESON_TAC[];DISCH_THEN(fun eq -> CONTR_TAC (MP (NOT_ELIM (WORD_BLAST (mk_neg(concl eq)))) eq))]]);;

let HT_DN_EQ = prove
 (`!es bits table limit leaf n p g nodes nt s i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_dc_eqleaf leaf /\ ht_bin_live 1 n p i /\ ht_dn_head nodes s i = word 1073741825
    ==> ?a. g i = HEqM a`,
  REWRITE_TAC[ht_dn_head;ht_bin_graph;ht_dc_eqleaf] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REWRITE_TAC[ht_bin_rows;ht_bin_node;ht_bin_shape] THEN DISCH_THEN STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC;ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    let l,r = dest_eq(concl th) in
    if l = `u:int32` then
      SUBGOAL_THEN (mk_eq(r,`word 1073741825:int32`)) MP_TAC THENL
       [ASM_MESON_TAC[];DISCH_THEN(fun eq -> CONTR_TAC (MP (NOT_ELIM (WORD_BLAST (mk_neg(concl eq)))) eq))]
    else failwith "tag"));;
