(* The body comes from the abstraction, not from the application.
   The comparison of IDs identifies the actual bound variable. *)
needs "../../proof/bin_basic_logic.ml";;

let HT_DN_ABS = prove
 (`!es bits table limit leaf n p g nodes nt s i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_bin_live 1 n p i /\ word_ushr (ht_dn_head nodes s i) 29 = word 4
    ==> ht_bin_live 1 n p (ht_dn_left nodes s i) /\ ht_bin_live 1 n p (ht_dn_right nodes s i) /\
        ?x a. g i = HAbsM (ht_user x) a (g (ht_dn_right nodes s i)) /\
              g (ht_dn_left nodes s i) = HVarM (ht_user x) a`,
  REWRITE_TAC[ht_dn_left;ht_dn_head;ht_dn_right;ht_bin_graph;ht_bin_leaves] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REWRITE_TAC[ht_bin_rows;ht_bin_node;ht_bin_shape;ht_bin_child] THEN
  DISCH_THEN STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(u:int32) < 1610612736` ASSUME_TAC THENL [ASM_MESON_TAC[];HT_BIN_HAVE HT_DN_TAG] THEN
    SUBGOAL_THEN `word_ushr (u:int32) 29 = word 4` ASSUME_TAC THENL
     [ASM_MESON_TAC[];RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_ushr (u:int32) 29 = word 4`;VAL_WORD;
        DIMINDEX_32]) THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `word_ushr (word_or (x:int32) (word 1610612736)) 29 = word 4` MP_TAC THENL
     [ASM_MESON_TAC[];DISCH_THEN(MP_TAC o AP_TERM `bit 0:int32->bool`) THEN CONV_TAC WORD_BLAST];
    SUBGOAL_THEN `val(x:int32) < 134217728` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_BIN_LIVE];ASM_SIMP_TAC[GSYM ht_seek_mark;HT_SEEK_MARK] THEN MESON_TAC[]]]);;

let HT_BR_REDEX = prove
 (`!es bits table limit leaf n p g nodes nt s i axs db sets.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_bin_live 1 n p i /\
    ht_br_beta (ht_dn_head nodes s i) (ht_dn_head nodes s (ht_dn_left nodes s i))
               (ht_dn_right nodes s i)
    ==> ht_pub_fact axs es db (ht_bin_live 1 n p) g sets i
         (ht_dn_right nodes s (ht_dn_left nodes s i)) (word 0) []`,
  REWRITE_TAC[ht_br_beta;GSYM ht_dn_left] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_dn_open HT_DN_APP `i:int32` THEN ht_dn_open HT_DN_ABS `ht_dn_left nodes s i` THEN
  MATCH_MP_TAC HT_BR_REDUCE THEN MAP_EVERY EXISTS_TAC [`x:string`;`a:ht_plain_type`] THEN
  REPEAT(FIRST[FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]) THENL
   [UNDISCH_TAC `ht_bin_live 1 n p (ht_dn_right nodes s (ht_dn_left nodes s i))` THEN
    REWRITE_TAC[ht_bin_live;GSYM VAL_EQ_0] THEN ARITH_TAC;
    ASM_MESON_TAC[];
    SUBGOAL_THEN `?ty. ht_pgood es (HVarM (ht_user x) a) ty` MP_TAC THENL
     [ASM_MESON_TAC[HT_BT_ROW];REWRITE_TAC[ht_pgood;ht_plain_good;ht_plain_language] THEN MESON_TAC[]];
    ASM_MESON_TAC[HT_BT_ROW]]);;
