(* The successful leaf and shared-node exits both imply equality in
   the current environments. No injectivity of filter bits is needed. *)
needs "../../proof/bin_alpha_env.ml";;

let ht_alpha_eq = new_definition
 `ht_alpha_eq es p t <=> ht_fast_compare [] [] (MAP FST es) (MAP SND es) p t`;;

let HT_ALPHA_ROOT = prove
 (`!p t. ht_alpha_eq [] p t <=> ht_plain_view p = ht_plain_view t`,
  REWRITE_TAC[ht_alpha_eq;MAP;HT_FAST_COMPARE_ROOT]);;

let HT_ALPHA_COMB = prove
 (`!es f g p q. ht_alpha_eq es f g /\ ht_alpha_eq es p q ==>
    ht_alpha_eq es (HAppM f p) (HAppM g q)`,
  REWRITE_TAC[ht_alpha_eq] THEN MESON_TAC[HT_FAST_COMPARE_APP]);;

let HT_ALPHA_ABS = prove
 (`!es x y a p q. ht_alpha_eq (CONS ((x,a),(y,a)) es) p q ==>
    ht_alpha_eq es (HAbsM x a p) (HAbsM y a q)`,
  REWRITE_TAC[ht_alpha_eq;ht_fast_compare;MAP;ht_plain_view;ht_fast_scope;
              HT_FAST_SCOPE_PUSH;HT_FAST_SUBST_NIL] THEN MESON_TAC[]);;

let HT_ALPHA_FREE = prove
 (`!e t.
    (!x a. MEM (x,a) e ==> ?n. x = ht_user n) /\
    (!x a. ht_seek_free t x a ==> t = HVarM (ht_user x) a) /\
    (!x a. t = HVarM (ht_user x) a ==> ~MEM (ht_user x,a) e)
    ==> ht_fast_scope e 0 (ht_plain_view t) = ht_plain_view t`,
  REWRITE_TAC[ht_seek_free] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FAST_SCOPE_FREE THEN ASM_MESON_TAC[]);;

let HT_ALPHA_LEAF_OK = prove
 (`!live g var path es i j.
    ht_alpha_env g var path es /\ ht_seek_ids live g var /\
    live i /\ live j /\ val i < 134217728 /\ val j < 134217728 /\
    (!x a. ht_seek_free (g i) x a ==> var x a = i) /\
    ht_alpha_scan path i j ==> ht_alpha_eq es (g i) (g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_USERS THEN
  FIRST_ASSUM (MP_TAC o SPECL [`i:int32`;`j:int32`] o MATCH_MP HT_ALPHA_RESOLVE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_seek_ids];ALL_TAC] THEN
  REWRITE_TAC[ht_alpha_resolution] THEN STRIP_TAC THENL
   [REWRITE_TAC[ht_alpha_eq;ht_fast_compare;HT_FAST_SUBST_NIL] THEN
    UNDISCH_THEN `(i:int32) = j` (SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ht_plain_view ((g:int32->ht_plain_tm) i)` THEN
    CONJ_TAC THENL [ALL_TAC;CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC HT_ALPHA_FREE THEN ASM_MESON_TAC[ht_seek_ids];
    ASM_REWRITE_TAC[ht_alpha_eq] THEN MATCH_MP_TAC HT_FAST_COMPARE_BOUND THEN ASM_REWRITE_TAC[]]);;

let ht_alpha_mask = new_definition
 `ht_alpha_mask (bits:string->ht_plain_type->num) (mask:int64) es <=>
   !v. MEM v es /\ ~(FST v = SND v) ==>
       ?x a y b. v = ((ht_user x,a),(ht_user y,b)) /\
                 bit (bits x a) mask /\ bit (bits y b) mask`;;

let HT_ALPHA_MASK_EMPTY = prove
 (`!bits mask. ht_alpha_mask bits mask []`, REWRITE_TAC[ht_alpha_mask;MEM]);;

let HT_ALPHA_MASK_BIND = prove
 (`!bits mask es i j g x y a fx fy.
    ht_alpha_mask bits mask es /\
    (g:int32->ht_plain_tm) i = HVarM (ht_user x) a /\ g j = HVarM (ht_user y) a /\
    ht_bin_filter bits (g i) fx /\ ht_bin_filter bits (g j) fy
    ==> ht_alpha_mask bits (ht_alpha_grow i j mask fx fy)
          (CONS ((ht_user x,a),(ht_user y,a)) es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `bit ((bits:string->ht_plain_type->num) x a) (fx:int64) /\ bit (bits y a) (fy:int64)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BIN_VARIABLE_BIT];ALL_TAC] THEN
  UNDISCH_TAC `ht_alpha_mask bits mask es` THEN
  REWRITE_TAC[ht_alpha_mask;ht_alpha_grow;MEM] THEN
  DISCH_THEN (LABEL_TAC "tail") THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) MP_TAC) THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:string`;`a:ht_plain_type`;`y:string`;`a:ht_plain_type`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BIT_WORD_OR_ALT] THEN
    ASM_MESON_TAC[injectivity "ht_plain_tm"];
    DISCH_TAC THEN REMOVE_THEN "tail" (MP_TAC o SPEC `v:(string#ht_plain_type)#(string#ht_plain_type)`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    COND_CASES_TAC THEN SIMP_TAC[BIT_WORD_OR_ALT]]);;

let HT_ALPHA_SHARED = prove
 (`!bits mask es t flags.
    ht_alpha_mask bits mask es /\ ht_bin_filter bits t flags /\
    word_and flags mask = word 0 ==> ht_alpha_eq es t t`,
  REWRITE_TAC[ht_alpha_mask;ht_bin_filter;ht_alpha_eq] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FAST_COMPARE_SHARED THEN REWRITE_TAC[HT_FAST_SUBST_NIL] THEN
  UNDISCH_TAC `word_and (flags:int64) mask = word 0` THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_0] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `v:(string#ht_plain_type)#(string#ht_plain_type)` THEN
  DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `v:(string#ht_plain_type)#(string#ht_plain_type)`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;
