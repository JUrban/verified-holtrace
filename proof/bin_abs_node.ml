(* The tag check is only on the first word. Its meaning for a leaf is
   supplied by the variable catalogue. No composite can pass it. *)
needs "../../proof/bin_abs_filter.ml";;

let ht_bin_varleaf = new_definition
 `ht_bin_varleaf leaf <=>
    !i t (u:int32) v k w. leaf (i:int32) t u (v:int32) (k:int32) (w:int64) /\
      word_ushr u 29 = word 1 ==> ?name a. t = HVarM (ht_user name) a`;;

let HT_BIN_VARLEAF = prove
 (`!leaf child i t u v k f.
    ht_bin_varleaf leaf /\ ht_bin_shape leaf child i t u v k f /\
    word_ushr u 29 = word 1 ==> ?name a. t = HVarM (ht_user name) a`,
  REWRITE_TAC[ht_bin_varleaf;ht_bin_shape] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC;ALL_TAC] THEN
  UNDISCH_TAC `word_ushr (u:int32) 29 = word 1` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> CONTR_TAC (MP (NOT_ELIM (WORD_BLAST (mk_neg(concl th)))) th)));;

let HT_BIN_BINDER_TYPE = prove
 (`!es bits table name a tx fx.
    ht_bin_term es bits table (HVarM (ht_user name) a) tx fx ==> a = table tx`,
  REWRITE_TAC[ht_bin_term;ht_pgood;ht_plain_good] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN MESON_TAC[]);;

let HT_BIN_ABS_TERM = prove
 (`!es bits table name a body tx ty fx fy k flags.
    ht_bin_term es bits table (HVarM (ht_user name) a) tx fx /\
    ht_bin_term es bits table body ty fy /\
    ht_bin_type_row table k (word 4) tx ty /\
    ht_bin_filter bits (HAbsM (ht_user name) a body) flags
    ==> ht_bin_term es bits table (HAbsM (ht_user name) a body) k flags`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BIN_BINDER_TYPE THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_term;ht_bin_type_row;ht_pgood;ht_plain_good;
                              ht_plain_language]) THEN
  REWRITE_TAC[ht_bin_term;ht_pgood;ht_plain_good;ht_plain_language] THEN
  ASM_MESON_TAC[ht_plain_has_type_RULES]);;

let HT_BIN_LABELS_ADD = prove
 (`!n p n' p' z g var t.
    ht_bin_labels (ht_bin_live 1 n p) g var /\ ht_bin_fresh 1 n p z n' p' /\
    (!x a. ~(t = HVarM (ht_user x) a)) ==>
    ht_bin_labels (ht_bin_live 1 n' p') (ht_bin_add g z t) var`,
  REWRITE_TAC[ht_bin_labels;ht_bin_add] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_ABS_BUILD = prove
 (`!nodes nt s t es bits table limit leaf n p g n' p' z x y tx ty fx fy k flags name a.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_tables nodes nt /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    g x = HVarM (ht_user name) a /\
    ht_bin_term es bits table (g x) tx fx /\ ht_bin_term es bits table (g y) ty fy /\
    ht_bin_type_row table k (word 4) tx ty /\ val k < limit /\
    ht_bin_filter bits (HAbsM (ht_user name) a (g y)) flags /\
    ht_bin_node nodes nt z (ht_seek_mark x) y k flags t /\
    ht_bin_preserve [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] s t ==>
    ht_bin_graph es bits table limit leaf n' p'
      (ht_bin_add g z (HAbsM (ht_user name) a (g y))) (ht_bin_rows nodes nt t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_BIN_GRAPH_ADD THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`p:num`;`ht_bin_rows nodes nt s`;`ht_seek_mark x`;
    `y:int32`;`k:int32`;`flags:int64`] THEN ASM_REWRITE_TAC[ht_bin_rows] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_ABS_TERM THEN
    MAP_EVERY EXISTS_TAC [`tx:int32`;`ty:int32`;`fx:int64`;`fy:int64`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[ht_bin_shape] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int32`;`name:string`;`a:ht_plain_type`;`(g:int32->ht_plain_tm) y`] THEN
    ASM_REWRITE_TAC[ht_seek_mark] THEN ASM_MESON_TAC[];
    MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`z:int32`;`s:x86state`;`t:x86state`;
                   `n:num`;`p:num`;`n':num`;`p':num`] HT_BIN_KEEP_LIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_OUTSIDE THEN ASM_REWRITE_TAC[];
      SIMP_TAC[ht_bin_rows]]]);;
