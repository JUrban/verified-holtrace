(* Soundness of the fused step in fast/FORMAT.md. A stored context can
   overestimate the hypotheses of its proof. For instance, DED can retain
   a different representative of an alpha class it could have removed.
   No weakening rule is added to the direct calculus. *)
needs "../proof/plain_theory.ml";;

let ht_fast_proof = new_definition
 `ht_fast_proof axs es h p <=>
    ?k. k SUBSET h /\ ht_pderives axs es k p`;;

let HT_FAST_EMPTY = prove
 (`!axs es p. ht_fast_proof axs es {} p <=> ht_pderives axs es {} p`,
  REWRITE_TAC[ht_fast_proof;SUBSET_EMPTY] THEN MESON_TAC[]);;

let HT_FAST_WEAKEN = prove
 (`!axs es h g p. ht_fast_proof axs es h p /\ h SUBSET g
    ==> ht_fast_proof axs es g p`,
  REWRITE_TAC[ht_fast_proof] THEN MESON_TAC[SUBSET_TRANS]);;

let HT_FAST_MP = prove
 (`!axs es h k p q.
    ht_fast_proof axs es h (ht_plain_eq HBoolT p q) /\
    ht_fast_proof axs es k p ==> ht_fast_proof axs es (h UNION k) q`,
  REWRITE_TAC[ht_fast_proof;ht_pderives] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:ht_view_tm->bool` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `v:ht_view_tm->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u UNION (v:ht_view_tm->bool)` THEN CONJ_TAC THENL
   [ASM SET_TAC[]; MATCH_MP_TAC (ht_plain_rule 7) THEN
    EXISTS_TAC `p:ht_view_tm` THEN ASM_REWRITE_TAC[]]);;

let HT_FAST_DED = prove
 (`!axs es h k p q. ht_fast_proof axs es h p /\ ht_fast_proof axs es k q
    ==> ht_fast_proof axs es ((h DELETE q) UNION (k DELETE p)) (ht_plain_eq HBoolT p q)`,
  REWRITE_TAC[ht_fast_proof;ht_pderives] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:ht_view_tm->bool` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `v:ht_view_tm->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(u DELETE q) UNION (v DELETE (p:ht_view_tm))` THEN CONJ_TAC THENL
   [ASM SET_TAC[]; MATCH_MP_TAC (ht_plain_rule 8) THEN ASM_REWRITE_TAC[]]);;

(* PROVE_HYP derived from DEDUCT_ANTISYM and EQ_MP. The premise used to
   discharge p can itself depend on p, or on later hypotheses. *)
let HT_FAST_CUT = prove
 (`!axs es h g p q. ht_fast_proof axs es g p /\ ht_fast_proof axs es h q
    ==> ht_fast_proof axs es (g UNION (h DELETE p)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FAST_WEAKEN THEN
  EXISTS_TAC `((g DELETE q) UNION (h DELETE p)) UNION (g:ht_view_tm->bool)` THEN
  CONJ_TAC THENL [ALL_TAC;SET_TAC[]] THEN MATCH_MP_TAC HT_FAST_MP THEN
  EXISTS_TAC `p:ht_view_tm` THEN ASM_SIMP_TAC[HT_FAST_DED]);;

(* Discharge a finite family against a common output context. No order
   on hypotheses or injectivity of the substitution is required. *)
let HT_FAST_DISCHARGE = prove
 (`!axs es h. FINITE h ==> !g c.
       ht_fast_proof axs es (h UNION g) c /\
       (!p. p IN h ==> p IN g \/ ht_fast_proof axs es g p)
       ==> ht_fast_proof axs es g c`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[UNION_EMPTY;IN_INSERT] THEN CONJ_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:ht_view_tm`;`h:ht_view_tm->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "main") (LABEL_TAC "prem")) THEN
  USE_THEN "ih" MATCH_MP_TAC THEN CONJ_TAC THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
  USE_THEN "prem" (MP_TAC o SPEC `p:ht_view_tm`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN MATCH_MP_TAC HT_FAST_WEAKEN THENL
   [EXISTS_TAC `(p INSERT h) UNION (g:ht_view_tm->bool)` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    EXISTS_TAC `g UNION (((p INSERT h) UNION g) DELETE (p:ht_view_tm))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_FAST_CUT THEN ASM_REWRITE_TAC[];SET_TAC[]]]);;

let HT_FAST_INST = prove
 (`!axs es h p sub.
      ht_fast_proof axs es h p /\ ht_plain_replacements (ht_parity es) (ht_psymbol es) sub
      ==> ht_fast_proof axs es (IMAGE (ht_view_subst sub) h) (ht_view_subst sub p)`,
  REWRITE_TAC[ht_fast_proof;ht_pderives] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:ht_view_tm->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (ht_view_subst sub) k` THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN MATCH_MP_TAC (ht_plain_rule 9) THEN ASM_REWRITE_TAC[]);;

let HT_FAST_TINST = prove
 (`!axs es h p sub.
      ht_fast_proof axs es h p /\ ALL (\q. ht_plain_ok (ht_parity es) (FST q)) sub
      ==> ht_fast_proof axs es (IMAGE (ht_view_inst sub) h) (ht_view_inst sub p)`,
  REWRITE_TAC[ht_fast_proof;ht_pderives] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:ht_view_tm->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (ht_view_inst sub) k` THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN MATCH_MP_TAC (ht_plain_rule 10) THEN ASM_REWRITE_TAC[]);;

(* Both LEM and LEMS have this interface. The optional EQ_MP is applied
   to the instantiated conclusion, even if it first becomes an equation
   by substitution. Its premise must also be proved under g. *)
let ht_fast_result = new_definition
 `ht_fast_result axs es g t q <=>
    t = q \/ (?p. t = ht_plain_eq HBoolT p q /\ ht_fast_proof axs es g p)`;;

let HT_FAST_LEM = prove
 (`!axs es h c sub g q.
    FINITE h /\ ht_fast_proof axs es h c /\
    ht_plain_replacements (ht_parity es) (ht_psymbol es) sub /\
    (!p. p IN h ==> ht_view_subst sub p IN g \/ ht_fast_proof axs es g (ht_view_subst sub p)) /\
    ht_fast_result axs es g (ht_view_subst sub c) q
    ==> ht_fast_proof axs es g q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_fast_proof axs es g (ht_view_subst sub c)` ASSUME_TAC THENL
   [MP_TAC (SPECL [`axs:ht_plain_tm->bool`;`es:ht_plain_entry list`;
       `IMAGE (ht_view_subst sub) h`] HT_FAST_DISCHARGE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_FAST_WEAKEN THEN EXISTS_TAC `IMAGE (ht_view_subst sub) h` THEN
      CONJ_TAC THENL [MATCH_MP_TAC HT_FAST_INST THEN ASM_REWRITE_TAC[];SET_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  UNDISCH_TAC `ht_fast_result axs es g (ht_view_subst sub c) q` THEN
  REWRITE_TAC[ht_fast_result] THEN ASM_MESON_TAC[HT_FAST_MP;UNION_IDEMPOT]);;
