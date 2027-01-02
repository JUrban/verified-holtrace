(* The fields for a new node are selected by two independent bits:
   its lifetime must be compatible with the children and its kind
   must agree with the pending construction. *)
needs "../../proof/bin_build_inspect.ml";;

let ht_bb_pair = new_definition
 `ht_bb_pair (g:int32->ht_plain_tm) (h:int32) x y tm <=>
    if bit 29 h then ?name a. g x = HVarM (ht_user name) a /\ tm = HAbsM (ht_user name) a (g y)
    else tm = HAppM (g x) (g y)`;;

let HT_BB_FRESH = prove
 (`!n p h g x y.
    ht_bin_bounds 1 n p /\ ht_bin_live 1 n p x /\ ht_bin_live 1 n p y /\
    ht_bb_enough h (word n) (word p) x y ==>
    let z = ht_bin_dest (word n) (word p) h in
    ht_bin_fresh 1 n p z (ht_bin_next_n (word n) h) (ht_bin_next_p (word p) h) /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BB_WORD THEN
  UNDISCH_TAC `ht_bb_enough h (word n) (word p) x y` THEN
  REWRITE_TAC[ht_bb_enough;ht_bin_fresh;ht_bin_child;ht_bin_dest;ht_bin_next_n;ht_bin_next_p] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[ht_bin_pers] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let HT_BB_COUNTS = prove
 (`!ctl n p h s.
    ht_bin_bounds 1 n p /\
    read (memory :> bytes32 ctl) s = (if bit 31 h then word n else word_add (word n) (word 1)) /\
    read (memory :> bytes32 (word_add ctl (word 4))) s =
      (if bit 31 h then word_add (word p) (word 1) else word p)
    ==> ht_bb_counts ctl (ht_bin_next_n (word n) h) (ht_bin_next_p (word p) h) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_WORD THEN
  ASM_REWRITE_TAC[ht_bb_counts;ht_bin_next_n;ht_bin_next_p;GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let HT_BB_KIND = prove
 (`!leaf n p g z h x y tm k f.
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    ht_bb_pair g h x y tm ==>
    ht_bin_shape leaf (ht_bin_child n p g z) z tm (ht_bb_written h x) y k f /\
    (!name a. ~(tm = HVarM (ht_user name) a))`,
  REWRITE_TAC[ht_bb_written;ht_bb_pair;ht_seek_mark;ht_bin_shape] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "ht_plain_tm"] THEN ASM_MESON_TAC[]);;

let HT_BB_PAIR_BITS = prove
 (`!es bits mask g b i h x y tm fx fy fp.
    ht_bb_result es bits mask g b (g i) tm /\ ht_bb_pair g h x y tm /\
    ht_bin_filter bits (g x) fx /\ ht_bin_filter bits (g y) fy /\ ht_bin_filter bits (g i) fp
    ==> ht_bin_filter bits tm (ht_bb_flags h fx fy fp (ht_mb_values b))`,
  REWRITE_TAC[ht_bb_pair;ht_bb_flags;ht_bb_result] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MB_BUILD_BITS THEN
    MAP_EVERY EXISTS_TAC [`mask:int64`;`g:int32->ht_plain_tm`;`(g:int32->ht_plain_tm) i`] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_filter]) THEN
    REWRITE_TAC[ht_bin_filter;ht_view_free;ht_plain_view;BIT_WORD_OR_ALT] THEN ASM_MESON_TAC[]]);;

let HT_BB_ADD = prove
 (`!es bits mask table limit leaf n p g b i h x y tm z k fx fy fp n' p' nodes nt s t.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_tables nodes nt /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    ht_bb_result es bits mask g b (g i) tm /\ ht_bb_pair g h x y tm /\
    val k < limit /\ ht_pgood es (g i) (table k) /\
    ht_bin_filter bits (g x) fx /\ ht_bin_filter bits (g y) fy /\ ht_bin_filter bits (g i) fp /\
    ht_bb_write nodes nt z s t /\
    ht_bin_node nodes nt z (ht_bb_written h x) y k (ht_bb_flags h fx fy fp (ht_mb_values b)) t
    ==> ht_bin_graph es bits table limit leaf n' p' (ht_bin_add g z tm) (ht_bin_rows nodes nt t) /\
        (!name a. ~(tm = HVarM (ht_user name) a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let flags = `ht_bb_flags h fx fy fp (ht_mb_values b)` in
  HT_BIN_HAVE (INST [flags,`f:int64`] (SPEC_ALL HT_BB_KIND)) THEN
  HT_BIN_HAVE (SPEC_ALL HT_BB_PAIR_BITS) THEN
  HT_BIN_HAVE HT_BB_WRITE_KEEP THEN HT_BIN_HAVE HT_BB_OUTSIDE THEN
  CONJ_TAC THENL [ALL_TAC;ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_BIN_GRAPH_ADD THEN MAP_EVERY EXISTS_TAC
   [`n:num`;`p:num`;`ht_bin_rows nodes nt s`;`ht_bb_written h x`;`y:int32`;`k:int32`;flags] THEN
  ASM_REWRITE_TAC[ht_bin_term] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_bin_rows];
    ASM_MESON_TAC[ht_bb_result];
    MATCH_MP_TAC HT_BIN_KEEP_LIVE THEN MAP_EVERY EXISTS_TAC [`z:int32`;`n':num`;`p':num`] THEN
    ht_mt_done_tac]);;

let HT_BB_REBASE = prove
 (`!pc D es bits mask n p g b path pat goal n' p' h c.
    ht_bb_answer pc D es bits mask n p g b path pat goal /\
    ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') h /\ ht_mb_extends b c
    ==> ht_bb_answer pc D es bits mask n' p' h c path pat goal`,
  REWRITE_TAC[ht_bb_answer] THEN
  MESON_TAC[el 1 (CONJUNCTS HT_BB_GROWTH);el 1 (CONJUNCTS HT_MB_EXTENDS)]);;

let HT_BB_ADDED = prove
 (`!pc D es bits mask n p g b path i goal n' p' tm z t.
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
    ht_bb_result es bits mask g b (g i) tm /\ ht_bin_fresh 1 n p z n' p' /\
    D n' p' (ht_bin_add g z tm) b path t /\ read R10 t = word(LENGTH path) /\
    read RIP t = word(pc+211) /\ read RAX t = word_zx z
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_answer` (fun th -> MATCH_MP_TAC(SPECL
    [`n':num`;`p':num`;`ht_bin_add g z tm`;`b:ht_match_book`;`z:int32`;ht_bb_t]
    (REWRITE_RULE[ht_bb_answer] th))) THEN
  ASM_SIMP_TAC[ht_bb_done;HT_BB_GROWTH;HT_MB_EXTENDS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_BIN_FRESH];ALL_TAC] THEN
  ONCE_REWRITE_TAC[prove(`!g z tm. ht_bin_add g z tm z = tm`,REWRITE_TAC[ht_bin_add])] THEN
  MATCH_MP_TAC HT_BB_LATER THEN
  MAP_EVERY EXISTS_TAC [`ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;`b:ht_match_book`;`ht_bin_live 1 n' p'`] THEN
  ASM_SIMP_TAC[HT_MB_EXTENDS;HT_BB_GROWTH]);;
