(* The work list contains pending right children and the IDs of enclosing
   binders. A successful negative query need only show that every relevant
   variable free in the current term is hidden by a marker on this list. *)
needs "../../proof/bin_seek_code.ml";;

let ht_seek_free = new_definition
 `ht_seek_free t x a <=> ht_view_free (ht_user x) a (ht_plain_view t)`;;

let ht_seek_query = new_definition
 `ht_seek_query (bits:string->ht_plain_type->num) var (mask:int64) (skip:int32) (want:int32) x a <=>
    bit (bits x a) mask /\ ~(var x a = skip) /\ (want = word 0 \/ want = var x a)`;;

let ht_seek_clear = new_definition
 `ht_seek_clear query var path t <=>
    !x a. ht_seek_free t x a /\ query x a ==> MEM (ht_seek_mark (var x a)) path`;;

(* The index of every free variable is a live node for the same typed
   name. This is stronger than merely having no two variables at one ID. *)
let ht_seek_ids = new_definition
 `ht_seek_ids live (g:int32->ht_plain_tm) var <=>
    (!i x a. live i /\ g i = HVarM (ht_user x) a ==> var x a = i) /\
    (!i x a. live i /\ ht_seek_free (g i) x a ==>
             live (var x a) /\ g (var x a) = HVarM (ht_user x) a)`;;

let HT_SEEK_CLOSE_FREE = prove
 (`!t x a y b k. ht_view_free x a (ht_view_close y b k t) <=>
       ht_view_free x a t /\ ~(x = y /\ a = b)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_close;ht_view_free] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(COND_CASES_TAC THEN REWRITE_TAC[ht_view_free]) THEN ASM_MESON_TAC[]);;

let HT_SEEK_FREE_ABS = prove
 (`!x a t y b. ht_seek_free (HAbsM (ht_user x) a t) y b <=>
                 ht_seek_free t y b /\ ~(y = x /\ b = a)`,
  REWRITE_TAC[ht_seek_free;ht_plain_view;ht_view_free;HT_SEEK_CLOSE_FREE;HT_NAMESPACES]);;

let HT_SEEK_MISS = prove
 (`!bits var mask skip want path t flags.
     ht_bin_filter bits t flags /\ word_and flags mask = word 0
     ==> ht_seek_clear (ht_seek_query bits var mask skip want) var path t`,
  REWRITE_TAC[ht_bin_filter;ht_seek_clear;ht_seek_query;ht_seek_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `word_and (flags:int64) mask = word 0` THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_0] THEN
  DISCH_THEN(MP_TAC o SPEC `(bits:string->ht_plain_type->num) x a`) THEN ASM_MESON_TAC[]);;

let HT_SEEK_MARK = prove
 (`(!i:int32. bit 31 (ht_seek_mark i)) /\
   (!i:int32. val i < 134217728 ==>
      ~bit 31 i /\ ht_seek_low (ht_seek_mark i) = i /\
      ht_seek_low (word_or i (word 1610612736)) = i /\
      ~bit 31 (word_or i (word 1610612736)) /\
      1610612736 <= val(word_or i (word 1610612736)) /\
      1610612736 <= val(ht_seek_mark i))`,
  REWRITE_TAC[ht_seek_low;ht_seek_mark] THEN CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;ALL_TAC] THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_and (i:int32) (word 134217727) = i` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `134217727 = 2 EXP 27 - 1`] THEN
    REWRITE_TAC[WORD_AND_MASK_WORD;ARITH_RULE `2 EXP 27 = 134217728`] THEN
    ASM_SIMP_TAC[MOD_LT;WORD_VAL];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [POP_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    POP_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    POP_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    POP_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    MP_TAC (ISPECL [`i:int32`;`word 1610612736:int32`] (CONJUNCT2 VAL_WORD_OR_LE));
    MP_TAC (ISPECL [`i:int32`;`word 2147483648:int32`] (CONJUNCT2 VAL_WORD_OR_LE))] THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN ARITH_TAC);;

let HT_SEEK_PLAIN = prove
 (`!i:int32. val i < 134217728 ==> ~bit 31 i`,
  MESON_TAC[HT_SEEK_MARK]);;

let HT_SEEK_APP_CLEAR = prove
 (`!query var path f a (v:int32).
     ~bit 31 v /\ ht_seek_clear query var (CONS v path) f /\
     ht_seek_clear query var path a
     ==> ht_seek_clear query var path (HAppM f a)`,
  REWRITE_TAC[ht_seek_clear;ht_seek_free;ht_plain_view;ht_view_free;MEM] THEN
  MESON_TAC[CONJUNCT1 HT_SEEK_MARK]);;

let HT_SEEK_ABS_CLEAR = prove
 (`!live g var query path v j x b.
    ht_seek_ids live g var /\ live v /\ live j /\ g v = HVarM (ht_user x) b /\
    val(v:int32) < 134217728 /\
    (!i. live i ==> val i < 134217728) /\
    ht_seek_clear query var (CONS (ht_seek_mark v) path) (g j)
    ==> ht_seek_clear query var path (HAbsM (ht_user x) b (g j))`,
  REWRITE_TAC[ht_seek_ids;ht_seek_clear;HT_SEEK_FREE_ABS;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`y:string`;`a:ht_plain_type`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `live ((var:string->ht_plain_type->int32) y a) /\
                g (var y a) = HVarM (ht_user y) a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(ht_seek_mark ((var:string->ht_plain_type->int32) y a) = ht_seek_mark v)` ASSUME_TAC THENL
   [DISCH_THEN (MP_TAC o AP_TERM `ht_seek_low`) THEN
    ASM_SIMP_TAC[CONJUNCT2 HT_SEEK_MARK] THEN
    DISCH_TAC THEN SUBGOAL_THEN `HVarM (ht_user x) b = HVarM (ht_user y) a` MP_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[injectivity "ht_plain_tm";HT_NAMESPACES]];
    ASM_MESON_TAC[]]);;

let HT_SEEK_LEAF_CLEAR = prove
 (`!bits var mask skip want path t i.
    (!x a. ht_seek_free t x a ==> var x a = i) /\
    (i = skip \/ ~(want = word 0) /\ ~(want = i) \/ MEM (ht_seek_mark i) path)
    ==> ht_seek_clear (ht_seek_query bits var mask skip want) var path t`,
  REWRITE_TAC[ht_seek_clear;ht_seek_query] THEN MESON_TAC[]);;
