(* The assignment may still fail the end-of-step capture guard. Before
   that check a match has two consequences: equality for every valid
   completion, and an unconditional bound on new free variables. The
   latter permits building filtered nodes before the guard runs. *)
needs "../../proof/bin_match_book.ml";;

let ht_mb_fixed = new_definition
 `ht_mb_fixed (g:int32->ht_plain_tm) b =
    { (g (ht_mb_map b i),g i) | i | ~(ht_mb_map b i = word 0) }`;;

let ht_mb_scope = new_definition
 `ht_mb_scope (g:int32->ht_plain_tm) b =
    { (x,a) | ?i. MEM i (ht_mb_passed b) /\ g i = HVarM x a }`;;

let ht_mb_match = new_definition
 `ht_mb_match bits mask g b p t <=>
    ht_fast_match (ht_mb_active bits mask) (ht_mb_fixed g b) (ht_mb_scope g b) p t /\
    (!x a. ht_seek_free t x a ==> ht_seek_free p x a \/ bit (bits x a) (ht_mb_values b))`;;

let HT_MB_EXTEND = prove
 (`!bits mask g b c p t.
    ht_mb_match bits mask g b p t /\ ht_mb_extends b c
    ==> ht_mb_match bits mask g c p t`,
  REWRITE_TAC[ht_mb_match;ht_mb_extends] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_FAST_EXTEND THEN MAP_EVERY EXISTS_TAC [`ht_mb_fixed g b`;`ht_mb_scope g b`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET;ht_mb_fixed;ht_mb_scope;IN_ELIM_THM] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `i:int32` THEN ASM_SIMP_TAC[]; ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

let HT_MB_SKIP = prove
 (`!bits mask g b p t flags.
    ht_bin_filter bits p flags /\ word_and flags mask = word 0 /\
    ht_plain_view p = ht_plain_view t
    ==> ht_mb_match bits mask g b p t`,
  REWRITE_TAC[ht_mb_match] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FAST_WALK_SKIP THEN ASM_REWRITE_TAC[ht_mb_active] THEN
    UNDISCH_TAC `word_and (flags:int64) mask = word 0` THEN
    ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_0] THEN
    ASM_MESON_TAC[ht_bin_filter];
    ASM_REWRITE_TAC[ht_seek_free] THEN MESON_TAC[]]);;

let HT_MB_VALUE = prove
 (`!es bits mask live g b i t.
    ht_mb_valid es bits mask live g b /\ ~(ht_mb_map b i = word 0) /\
    ht_plain_view (g (ht_mb_map b i)) = ht_plain_view t
    ==> ht_mb_match bits mask g b (g i) t`,
  REWRITE_TAC[ht_mb_match;ht_mb_valid] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FAST_WALK_VALUE THEN EXISTS_TAC `(g:int32->ht_plain_tm) (ht_mb_map b i)` THEN
    ASM_REWRITE_TAC[ht_mb_fixed;IN_ELIM_THM] THEN EXISTS_TAC `i:int32` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[ht_bin_filter;ht_seek_free]]);;

let HT_MB_COMB = prove
 (`!bits mask g b p q t u.
    ht_mb_match bits mask g b p t /\ ht_mb_match bits mask g b q u
    ==> ht_mb_match bits mask g b (HAppM p q) (HAppM t u)`,
  REWRITE_TAC[ht_mb_match;ht_seek_free;ht_plain_view;ht_view_free] THEN
  MESON_TAC[HT_FAST_WALK_APP]);;

let HT_MB_ABS = prove
 (`!bits mask g b i x a p t.
    MEM i (ht_mb_passed b) /\ g i = HVarM (ht_user x) a /\
    ht_mb_match bits mask g b p t
    ==> ht_mb_match bits mask g b (HAbsM (ht_user x) a p) (HAbsM (ht_user x) a t)`,
  REWRITE_TAC[ht_mb_match;HT_SEEK_FREE_ABS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_FAST_WALK_ABS THEN ASM_REWRITE_TAC[ht_mb_scope;IN_ELIM_THM;PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_MB_BUILD_BITS = prove
 (`!bits mask g b p x a t f u.
    ht_mb_match bits mask g b p (HAbsM (ht_user x) a t) /\
    ht_bin_filter bits p f /\ ht_bin_filter bits t u
    ==> ht_bin_filter bits (HAbsM (ht_user x) a t)
          (word_and u (word_or f (ht_mb_values b)))`,
  REWRITE_TAC[ht_mb_match;ht_bin_filter;GSYM ht_seek_free;HT_SEEK_FREE_ABS;
              BIT_WORD_AND_ALT;BIT_WORD_OR_ALT] THEN MESON_TAC[]);;
