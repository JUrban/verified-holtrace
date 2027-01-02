(* The comparison is relative to two name stacks. The free-variable
   bound is unconditional, even when the final capture guard will fail. *)
needs "../../proof/bin_leaf.ml";;

let ht_gg_match = new_definition
 `ht_gg_match bits mask g b env p t <=>
    (!sub. ht_fast_complete (ht_mb_active bits mask) (ht_mb_fixed g b) (ht_mb_scope g b) sub
           ==> ht_fast_compare [] sub (MAP FST env) (MAP SND env) p t) /\
    (!x a. ht_seek_free t x a /\ ~MEM (ht_user x,a) (MAP SND env)
           ==> ht_seek_free p x a /\ ~MEM (ht_user x,a) (MAP FST env) \/
               bit (bits x a) (ht_mb_values b))`;;

let HT_GG_ROOT = prove
 (`!bits mask g b p t. ht_gg_match bits mask g b [] p t <=> ht_mb_match bits mask g b p t`,
  REWRITE_TAC[ht_gg_match;ht_mb_match;ht_fast_match;MAP;MEM;HT_FAST_COMPARE_ROOT]);;

let HT_GG_EARLIER = prove
 (`!bits mask g b c sub.
    ht_mb_extends b c /\
    ht_fast_complete (ht_mb_active bits mask) (ht_mb_fixed g c) (ht_mb_scope g c) sub ==>
    ht_fast_complete (ht_mb_active bits mask) (ht_mb_fixed g b) (ht_mb_scope g b) sub`,
  REWRITE_TAC[ht_mb_extends;ht_fast_complete] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_mb_fixed;ht_mb_scope;IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[ht_mb_fixed;ht_mb_scope;IN_ELIM_THM] THENL [EXISTS_TAC `i:int32`;ASM_MESON_TAC[]] THEN
  ASM_SIMP_TAC[]);;

let HT_GG_EXTEND = prove
 (`!bits mask g b c env p t.
    ht_gg_match bits mask g b env p t /\ ht_mb_extends b c
    ==> ht_gg_match bits mask g c env p t`,
  REWRITE_TAC[ht_gg_match] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_GG_EARLIER];ASM_MESON_TAC[ht_mb_extends]]);;

let HT_GG_APP = prove
 (`!bits mask g b env p q t u.
    ht_gg_match bits mask g b env p t /\ ht_gg_match bits mask g b env q u
    ==> ht_gg_match bits mask g b env (HAppM p q) (HAppM t u)`,
  REWRITE_TAC[ht_gg_match;ht_seek_free;ht_plain_view;ht_view_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_FAST_COMPARE_APP THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[]]);;

let HT_GG_ABS = prove
 (`!bits mask g b env x y a p t.
    ht_gg_match bits mask g b (CONS ((ht_user x,a),(ht_user y,a)) env) p t
    ==> ht_gg_match bits mask g b env (HAbsM (ht_user x) a p) (HAbsM (ht_user y) a t)`,
  REWRITE_TAC[ht_gg_match;HT_SEEK_FREE_ABS;MAP;MEM;PAIR_EQ;HT_NAMESPACES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_fast_compare;HT_FAST_SUBST_NIL]) THEN
    ASM_SIMP_TAC[ht_fast_compare;HT_FAST_SUBST_NIL;ht_plain_view;ht_fast_scope;
                 HT_FAST_SCOPE_PUSH;ht_view_subst];
    ASM_MESON_TAC[]]);;

let HT_GG_BOUND = prove
 (`!bits mask g b env x y a d.
    ht_fast_bound env (ht_user x,a) (ht_user y,d) ==>
    ht_gg_match bits mask g b env (HVarM (ht_user x) a) (HVarM (ht_user y) d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_gg_match] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_FAST_COMPARE_BOUND];
    REWRITE_TAC[ht_seek_free;ht_plain_view;ht_view_free] THEN
    ASM_MESON_TAC[HT_FAST_BOUND;HT_FAST_REF_FREE;distinctness "ht_view_tm"]]);;

let HT_GG_FREE = prove
 (`!bits mask g b env p t.
    ht_mb_match bits mask g b p t /\
    (!x a. MEM (x,a) (MAP FST env) ==> ~ht_view_free x a (ht_plain_view p)) /\
    (!x a. MEM (x,a) (MAP SND env) ==> ~ht_view_free x a (ht_plain_view t))
    ==> ht_gg_match bits mask g b env p t`,
  REWRITE_TAC[ht_gg_match;ht_mb_match;ht_fast_match;ht_fast_compare;HT_FAST_SUBST_NIL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ht_fast_scope (MAP FST (env:((string#ht_plain_type)#(string#ht_plain_type))list)) 0 (ht_plain_view p) = ht_plain_view p /\
      ht_fast_scope (MAP SND env) 0 (ht_plain_view t) = ht_plain_view t` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HT_FAST_SCOPE_FREE THEN ASM_MESON_TAC[];ASM_SIMP_TAC[]];
    ASM_MESON_TAC[ht_seek_free]]);;

let ht_gg_mask = new_definition
 `ht_gg_mask bits (active:int64) (d:int64) env <=>
    (!k. bit k active ==> bit k d) /\ ht_alpha_mask bits d env`;;

let HT_GG_MASK = prove
 (`(!bits mask. ht_gg_mask bits mask mask []) /\
   (!bits mask d env i j g x y a fx fy.
     ht_gg_mask bits mask d env /\
     (g:int32->ht_plain_tm) i = HVarM (ht_user x) a /\ g j = HVarM (ht_user y) a /\
     ht_bin_filter bits (g i) fx /\ ht_bin_filter bits (g j) fy
     ==> ht_gg_mask bits mask (ht_alpha_grow i j d fx fy)
          (CONS ((ht_user x,a),(ht_user y,a)) env))`,
  REWRITE_TAC[ht_gg_mask;HT_ALPHA_MASK_EMPTY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_alpha_grow] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[BIT_WORD_OR_ALT];
    ASM_MESON_TAC[HT_ALPHA_MASK_BIND]]);;

let HT_GG_MISS = prove
 (`!bits mask d env p f.
    ht_gg_mask bits mask d env /\ ht_bin_filter bits p f /\ word_and f d = word 0 ==>
    !x a. ht_view_free x a (ht_plain_view p) ==>
         ~ht_mb_active bits mask x a /\
         (!v. MEM v env /\ ~(FST v = SND v) ==> ~((x,a) = FST v) /\ ~((x,a) = SND v))`,
  REWRITE_TAC[ht_gg_mask;ht_alpha_mask;ht_bin_filter;ht_mb_active] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `word_and (f:int64) d = word 0` THEN ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN
  REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_0] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:(string#ht_plain_type)#(string#ht_plain_type)` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `v:(string#ht_plain_type)#(string#ht_plain_type)`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;

let HT_GG_SHARED = prove
 (`!bits mask g b d env p f.
    ht_gg_mask bits mask d env /\ ht_bin_filter bits p f /\ word_and f d = word 0 ==>
    ht_gg_match bits mask g b env p p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (SPEC_ALL HT_GG_MISS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ht_gg_match] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_FAST_COMPARE_SHARED THEN ASM_MESON_TAC[ht_fast_complete];
    REWRITE_TAC[ht_seek_free;MEM_MAP] THEN ASM_MESON_TAC[]]);;
