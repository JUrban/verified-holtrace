(* The search reads a projection of the two-area graph. It needs no
   type table or symbol strings. Only the variable table has to identify
   every live variable uniquely, including occurrences in subterms. *)
needs "../../proof/bin_seek.ml";;

let ht_bin_leaves = new_definition
 `ht_bin_leaves leaf <=>
    !i t (u:int32) v k w. leaf (i:int32) t u (v:int32) (k:int32) (w:int64)
       ==> val u < 1610612736 /\
           (!x a. ht_seek_free t x a ==> t = HVarM (ht_user x) a)`;;

let HT_BIN_SEARCH_FORM = prove
 (`!n p g var leaf i t u v k f.
    ht_bin_leaves leaf /\ ht_seek_ids (ht_bin_live 1 n p) g var /\
    ht_bin_live 1 n p i /\ g i = t /\
    ht_bin_shape leaf (ht_bin_child n p g i) i t u v k f
    ==> ht_seek_form (ht_bin_live 1 n p) g var (\j a. T) i t u v`,
  REWRITE_TAC[ht_bin_leaves;ht_seek_ids;ht_bin_shape;ht_bin_child;ht_seek_form;
              ht_seek_mark] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `x:int32` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int32`;`n':string`;`b:ht_plain_type`] THEN ASM_REWRITE_TAC[]]);;

let HT_BIN_SEARCH_STORE = prove
 (`!es bits table limit leaf n p g nodes nt var s.
     ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
     ht_bin_leaves leaf /\ ht_seek_ids (ht_bin_live 1 n p) g var ==>
     ht_seek_store nodes bits (ht_bin_live 1 n p) g var s`,
  REWRITE_TAC[ht_bin_graph;ht_seek_store] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int32` (X_CHOOSE_THEN `v:int32`
    (X_CHOOSE_THEN `k:int32` (X_CHOOSE_THEN `f:int64` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`u:int32`;`v:int32`;`f:int64`] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_bin_rows;ht_bin_node;ht_seek_row];
    ASM_MESON_TAC[ht_bin_term];
    MATCH_MP_TAC HT_BIN_SEARCH_FORM THEN
    MAP_EVERY EXISTS_TAC [`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
      `k:int32`;`f:int64`] THEN ASM_REWRITE_TAC[]]);;

let HT_BIN_BIT_RANGE = prove
 (`!w:int64. !i. bit i w ==> i < 64`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_LT;GSYM DIMINDEX_64] THEN MESON_TAC[BIT_TRIVIAL]);;

let HT_BIN_VARIABLE_BIT = prove
 (`!bits x a flags.
     ht_bin_filter bits (HVarM (ht_user x) a) flags ==> bit (bits x a) flags`,
  REWRITE_TAC[ht_bin_filter;ht_plain_view;ht_view_free] THEN MESON_TAC[]);;

(* Applications of the same zero return. A collision never warrants
   excluding a candidate. The selected variable can still be found among
   other variables with its bit. *)
let HT_BIN_NOT_FREE = prove
 (`!bits var x a flags t.
     ~(var x a = word 0) /\ ht_bin_filter bits (HVarM (ht_user x) a) flags /\
     ht_seek_clear (ht_seek_query bits var flags (word 0) (var x a)) var [] t
     ==> ~ht_seek_free t x a`,
  REWRITE_TAC[ht_seek_clear;ht_seek_query;MEM] THEN MESON_TAC[HT_BIN_VARIABLE_BIT]);;

let HT_BIN_CLOSED = prove
 (`!bits var t flags.
     ht_bin_filter bits t flags /\
     (!x a. ht_seek_free t x a ==> ~(var x a = word 0)) /\
     ht_seek_clear (ht_seek_query bits var (word_not(word 0)) (word 0) (word 0)) var [] t
     ==> ht_pclosed t`,
  REWRITE_TAC[ht_pclosed;ht_bin_filter;ht_seek_clear;ht_seek_query;ht_seek_free;
    MEM;BIT_WORD_NOT;BIT_WORD_0;DIMINDEX_64] THEN MESON_TAC[HT_BIN_BIT_RANGE]);;

let HT_BIN_HIDE = prove
 (`!bits var x a flags mask t.
    ht_bin_filter bits t flags /\
    (!y b. ht_seek_free t y b /\ var x a = var y b ==> y = x /\ b = a) /\
    ht_seek_clear (ht_seek_query bits var mask (var x a) (word 0)) var [] t
    ==> ht_bin_filter bits (HAbsM (ht_user x) a t) (word_and flags (word_not mask))`,
  REWRITE_TAC[ht_bin_filter;GSYM ht_seek_free;ht_seek_clear;ht_seek_query;
    HT_SEEK_FREE_ABS;MEM;BIT_WORD_NOT;BIT_WORD_AND_ALT;DIMINDEX_64] THEN
  MESON_TAC[HT_BIN_BIT_RANGE]);;

let HT_BIN_KEEP = prove
 (`!bits flags t x a. ht_bin_filter bits t flags ==>
     ht_bin_filter bits (HAbsM (ht_user x) a t) flags`,
  REWRITE_TAC[ht_bin_filter;GSYM ht_seek_free;HT_SEEK_FREE_ABS] THEN MESON_TAC[]);;

let ht_bin_labels = new_definition
 `ht_bin_labels live g var <=>
    !i x a. live i /\ g i = HVarM (ht_user x) a ==> var x a = (i:int32)`;;

let HT_BIN_IDS = prove
 (`!es bits table limit leaf n p g rows var.
    ht_bin_graph es bits table limit leaf n p g rows /\ ht_bin_leaves leaf /\
    ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ht_seek_ids (ht_bin_live 1 n p) g var`,
  REWRITE_TAC[ht_bin_graph;ht_bin_leaves;ht_bin_labels;ht_seek_ids] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t i. ht_bin_live 1 n p i /\ g i = t ==>
      !x a. ht_seek_free t x a ==> ht_bin_live 1 n p (var x a) /\
                                  g (var x a) = HVarM (ht_user x) a`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC HT_SEEK_INDUCT THEN X_GEN_TAC `t:ht_plain_tm` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") (LABEL_TAC "abs")) THEN
  X_GEN_TAC `i:int32` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  ASM_REWRITE_TAC[ht_bin_shape;ht_bin_child] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int32` (X_CHOOSE_THEN `v:int32`
    (X_CHOOSE_THEN `k:int32` (X_CHOOSE_THEN `f:int64` STRIP_ASSUME_TAC)))) THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:int32->ht_plain_tm) i = HVarM (ht_user x) a` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    REMOVE_THEN "app" (MP_TAC o SPECL [`f':ht_plain_tm`;`a:ht_plain_tm`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o SPEC `x:int32`) (MP_TAC o SPEC `v:int32`)) THEN
    ASM_REWRITE_TAC[ht_seek_free;ht_plain_view;ht_view_free] THEN MESON_TAC[];
    REMOVE_THEN "abs" (MP_TAC o SPECL [`ht_user n'`;`b:ht_plain_type`;`a:ht_plain_tm`]) THEN
    ASM_REWRITE_TAC[HT_SEEK_FREE_ABS] THEN DISCH_THEN(MP_TAC o SPEC `v:int32`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let HT_BIN_GRAPH_SEEK = prove
 (`!pc stack ra nodes nt i mask skip want work bits var es table limit leaf n p g.
    ht_seek_space pc stack nodes work /\ ht_bin_live 1 n p i /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;word_zx i;mask;word_zx skip;word_zx want;work] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 1 \/
           read RAX s = word 0 /\
           ht_seek_clear (ht_seek_query bits var mask skip want) var [] (g i)))
     (ht_seek_frame work)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_seek_ids (ht_bin_live 1 n p) g var` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_IDS THEN
    MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;
     `table:int32->ht_plain_type`;`limit:num`;
     `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`ht_bin_rows nodes nt s`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`i:int32`;
    `mask:int64`;`skip:int32`;`want:int32`;`work:int64`;`bits:string->ht_plain_type->num`;
    `ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;`var:string->ht_plain_type->int32`] HT_BIN_SEEK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_bin_graph;HT_BIN_LIVE];ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HT_BIN_SEARCH_STORE THEN
  MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`table:int32->ht_plain_type`;`limit:num`;
    `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`nt:int64`] THEN ASM_REWRITE_TAC[]);;
