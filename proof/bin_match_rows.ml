(* The interior filters can overestimate the set of free variables.
   At a variable leaf a hit must identify its actual bit. This is the
   extra obligation on VARS beyond the free-variable search interface. *)
needs "../../proof/bin_match_walk.ml";;

let ht_mt_variables = new_definition
 `ht_mt_variables bits leaf <=>
    !i t (u:int32) v k w mask. leaf (i:int32) t u (v:int32) (k:int32) (w:int64) /\
      word_ushr u 29 = word 1 /\ ~(word_and w mask = word 0) ==>
       ?n a. t = HVarM (ht_user n) a /\ bit (bits n a) mask`;;

let HT_MT_ONE = prove
 (`!w mask k. (!i. bit i w ==> i = k) /\ ~(word_and (w:int64) mask = word 0)
     ==> bit k mask`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `~(word_and (w:int64) mask = word 0)` THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_0] THEN ASM_MESON_TAC[]);;

let HT_MT_ACTIVE = prove
 (`!es bits table leaf child i t u v k f mask.
    ht_mt_variables bits leaf /\ ht_bin_shape leaf child i t u v k f /\
    ht_bin_term es bits table t k f /\ word_ushr u 29 = word 1 /\ ~(word_and f mask = word 0)
    ==> ?n. t = HVarM (ht_user n) (table k) /\ bit (bits n (table k)) mask`,
  REWRITE_TAC[ht_mt_variables;ht_bin_shape] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM (MP_TAC o SPECL [`i:int32`;`t:ht_plain_tm`;`u:int32`;`v:int32`;
      `k:int32`;`f:int64`;`mask:int64`]) THEN ANTS_TAC THENL [ht_mt_done_tac;ALL_TAC] THEN
    STRIP_TAC THEN EXISTS_TAC `n:string` THEN ASM_MESON_TAC[HT_BIN_BINDER_TYPE];
    ALL_TAC;ALL_TAC] THEN
  UNDISCH_TAC `word_ushr (u:int32) 29 = word 1` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> CONTR_TAC (MP (NOT_ELIM (WORD_BLAST (mk_neg(concl th)))) th)));;

let ht_mt_rows = new_definition
 `ht_mt_rows nodes nt es bits mask live g var (table:int32->ht_plain_type) K <=>
    !i. live i ==> ?u x tx fx.
      (!s. K s ==> ht_bin_node nodes nt i u x tx fx s) /\
      ht_bin_filter bits (g i) fx /\ ht_pgood es (g i) (table tx) /\
      (word_ushr u 29 = word 1 /\ ~(word_and fx mask = word 0) ==>
        ?n. g i = HVarM (ht_user n) (table tx) /\ bit (bits n (table tx)) mask) /\
      ht_seek_form live g var (\j t. T) i (g i) u x`;;

let HT_MT_ROW_KEEP = prove
 (`!pc stack nodes nt ctx work s t i u x tx fx.
    ht_mt_space pc stack nodes nt ctx work /\ ht_mt_saved ctx work s t /\
    val i < 134217728 /\ ht_bin_node nodes nt i u x tx fx s
    ==> ht_bin_node nodes nt i u x tx fx t`,
  REWRITE_TAC[ht_mt_space;ALLPAIRS;ht_mt_saved;ht_mt_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`[(ctx:int64,1074069568);(work:int64,1073741824)]`;
    `i:int32`] HT_BIN_ROW_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS];REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_node]) THEN ASM_SIMP_TAC[ht_bin_node]);;

let HT_MT_ROWS = prove
 (`!pc stack nodes nt ctx work s es bits mask table limit leaf n p g var.
    ht_mt_space pc stack nodes nt ctx work /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_seek_ids (ht_bin_live 1 n p) g var
    ==> ht_mt_rows nodes nt es bits mask (ht_bin_live 1 n p) g var table (ht_mt_saved ctx work s)`,
  REWRITE_TAC[ht_bin_graph;ht_mt_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN REWRITE_TAC[ht_bin_rows] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_MT_ROW_KEEP THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`stack:int64`;`ctx:int64`;`work:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_LIVE];
    ASM_MESON_TAC[ht_bin_term];
    ASM_MESON_TAC[ht_bin_term];
    STRIP_TAC THEN ASM_MESON_TAC[HT_MT_ACTIVE];
    ASM_MESON_TAC[HT_BIN_SEARCH_FORM]]);;

let ht_mt_take id head arg ty flags =
  ht_mt_reg `ht_mt_rows` (MP_TAC o SPEC id o REWRITE_RULE[ht_mt_rows]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN head (X_CHOOSE_THEN arg
    (X_CHOOSE_THEN ty (X_CHOOSE_THEN flags (CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_node;FORALL_AND_THM;TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]) STRIP_ASSUME_TAC)))));;
