(* The final input assignment wins if a key was listed repeatedly.
   Expanding the current map (even with duplicate keys) gives one
   simultaneous substitution for the whole lemma, including its inputs. *)
needs "../../proof/bin_match.ml";;

let ht_mb_sub = new_definition
 `ht_mb_sub (g:int32->ht_plain_tm) b =
    MAP (\i. (g (ht_mb_map b i),g i)) (ht_mb_bound b)`;;

let ht_mb_other = new_definition
 `ht_mb_other (g:int32->ht_plain_tm) b i j <=>
    j = i \/ (!x a. g i = HVarM (ht_user x) a ==> ~ht_seek_free (g (ht_mb_map b j)) x a)`;;

let ht_mb_safe = new_definition
 `ht_mb_safe g b i <=>
    (ht_mb_map b i = word 0 \/ ht_mb_map b i = i) /\
    (!j. MEM j (ht_mb_bound b) ==> ht_mb_other g b i j)`;;

let ht_mb_secure = new_definition
 `ht_mb_secure g b <=> !i. MEM i (ht_mb_passed b) ==> ht_mb_safe g b i`;;

let HT_MB_MEMBER = prove
 (`!g b t v. MEM (t,v) (ht_mb_sub g b) <=>
    ?i. MEM i (ht_mb_bound b) /\ t = g (ht_mb_map b i) /\ v = g i`,
  REWRITE_TAC[ht_mb_sub;MEM_MAP;PAIR_EQ] THEN MESON_TAC[]);;

let HT_MB_REPLACEMENTS = prove
 (`!es bits mask live g b. ht_mb_valid es bits mask live g b ==>
     ht_plain_replacements (ht_parity es) (ht_psymbol es) (ht_mb_sub g b)`,
  REWRITE_TAC[ht_mb_valid;ht_plain_replacements;HT_MB_MEMBER;ht_pgood] THEN MESON_TAC[]);;

let HT_MB_LOOKUP = prove
 (`!l:(ht_plain_tm#ht_plain_tm)list. !v t.
    MEM (t,v) l /\ (!u. MEM (u,v) l ==> u = t) ==> REV_ASSOCD v l v = t`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;MEM;REV_ASSOCD;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_MB_MAP = prove
 (`!es bits mask live g b var.
    ht_mb_valid es bits mask live g b /\ ht_bin_labels live g var
    ==> ht_fast_map (ht_mb_active bits mask) (ht_mb_sub g b)`,
  REWRITE_TAC[ht_fast_map] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN FIRST_ASSUM (X_CHOOSE_THEN `i:int32` STRIP_ASSUME_TAC o
    MATCH_MP (fst(EQ_IMP_RULE (SPECL [`g:int32->ht_plain_tm`;`b:ht_match_book`;
      `t:ht_plain_tm`;`v:ht_plain_tm`] HT_MB_MEMBER)))) THEN
  ht_mt_reg `ht_mb_valid` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mb_valid]) THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_labels]) THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (i:int32) (ht_mb_bound b)`))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_MB_LOOKUP THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    X_GEN_TAC `u:ht_plain_tm` THEN REWRITE_TAC[HT_MB_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int32` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(i:int32) = j` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[]];
    REWRITE_TAC[ht_mb_active] THEN ASM_MESON_TAC[]]);;

let HT_MB_FIXED = prove
 (`!es bits mask live g b. ht_mb_valid es bits mask live g b ==>
    ht_mb_fixed g b SUBSET set_of_list (ht_mb_sub g b)`,
  REWRITE_TAC[ht_mb_valid;ht_mb_fixed;SUBSET;IN_SET_OF_LIST;IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HT_MB_MEMBER] THEN EXISTS_TAC `i:int32` THEN ASM_MESON_TAC[]);;

let HT_MB_GUARD = prove
 (`!es bits mask live g b var.
    ht_mb_valid es bits mask live g b /\ ht_bin_labels live g var /\ ht_mb_secure g b
    ==> !x a. (x,a) IN ht_mb_scope g b ==> ht_fast_guard (ht_mb_sub g b) x a`,
  REWRITE_TAC[ht_mb_scope;IN_ELIM_THM;PAIR_EQ;ht_fast_guard;HT_MB_MEMBER;
              ht_mb_secure;ht_mb_valid;ht_bin_labels] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `live (i:int32) /\ ?n c. (g:int32->ht_plain_tm) i = HVarM (ht_user n) c`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `x = ht_user n /\ (a:ht_plain_type) = c` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "ht_plain_tm"];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (i:int32) (ht_mb_passed b)`))) THEN
  ht_mt_reg `ht_mb_safe` (CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[ht_mb_safe]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `j:int32` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `live (j:int32) /\ ~(ht_mb_map b j = word 0) /\ ht_mb_other g b i j`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `(j:int32) = i` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[]];
    UNDISCH_TAC `ht_mb_other g b i j` THEN REWRITE_TAC[ht_mb_other;ht_seek_free] THEN
    ASM_MESON_TAC[]]);;

let HT_MB_COMMIT = prove
 (`!es bits mask live g b var.
    ht_mb_valid es bits mask live g b /\ ht_bin_labels live g var /\ ht_mb_secure g b
    ==> ht_plain_replacements (ht_parity es) (ht_psymbol es) (ht_mb_sub g b) /\
        (!p t. ht_mb_match bits mask g b p t ==>
           ht_view_subst (ht_mb_sub g b) (ht_plain_view p) = ht_plain_view t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[HT_MB_REPLACEMENTS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mb_match] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FAST_COMMIT THEN
  MAP_EVERY EXISTS_TAC [`ht_mb_active bits mask`;`ht_mb_fixed g b`;`ht_mb_scope g b`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_MB_MAP;HT_MB_FIXED;HT_MB_GUARD]);;

let HT_MB_BIT_MISS = prove
 (`!w mask values k. bit k w /\ word_and (w:int64) (word_or mask values) = word 0
    ==> ~bit k mask /\ ~bit k values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `word_and (w:int64) (word_or mask values) = word 0` THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS] THEN REWRITE_TAC[BIT_WORD_AND_ALT;BIT_WORD_OR_ALT;BIT_WORD_0] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[DE_MORGAN_THM]);;

let HT_MB_MISS = prove
 (`!es bits mask live g b i f x a.
    ht_mb_valid es bits mask live g b /\ g i = HVarM (ht_user x) a /\
    bit (bits x a) f /\ word_and f (word_or mask (ht_mb_values b)) = word 0
    ==> ht_mb_safe g b i`,
  REWRITE_TAC[ht_mb_valid] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_MB_BIT_MISS THEN REWRITE_TAC[ht_mb_safe] THEN CONJ_TAC THENL
   [DISJ1_TAC THEN ASM_CASES_TAC `ht_mb_map b i = word 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `MEM (i:int32) (ht_mb_bound b)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (i:int32) (ht_mb_bound b)`))) THEN
    UNDISCH_TAC `(g:int32->ht_plain_tm) i = HVarM (ht_user x) a` THEN
    ASM_REWRITE_TAC[injectivity "ht_plain_tm";HT_NAMESPACES] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN ASM_MESON_TAC[];
    X_GEN_TAC `j:int32` THEN DISCH_TAC THEN REWRITE_TAC[ht_mb_other] THEN DISJ2_TAC THEN
    FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (j:int32) (ht_mb_bound b)`))) THEN
    ASM_REWRITE_TAC[injectivity "ht_plain_tm";HT_NAMESPACES] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_MESON_TAC[ht_bin_filter;ht_seek_free]]);;

let HT_MB_MISS_ALL = prove
 (`!es bits mask live g b.
    ht_mb_valid es bits mask live g b /\
    word_and (ht_mb_binders b) (word_or mask (ht_mb_values b)) = word 0
    ==> ht_mb_secure g b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_mb_secure] THEN
  ht_mt_reg `ht_mb_valid` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mb_valid]) THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[HT_MB_MISS]);;

let HT_MB_MISS_ONE = prove
 (`!es bits mask live g b i f.
    ht_mb_valid es bits mask live g b /\ MEM i (ht_mb_passed b) /\
    ht_bin_filter bits (g i) f /\ word_and f (word_or mask (ht_mb_values b)) = word 0
    ==> ht_mb_safe g b i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_mb_valid` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mb_valid]) THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (i:int32) (ht_mb_passed b)`))) THEN
  ASM_MESON_TAC[HT_BIN_VARIABLE_BIT;HT_MB_MISS]);;
