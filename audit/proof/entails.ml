(* The conclusion denotes a Boolean at every valuation, including
   valuations at which some hypotheses are false. This matters for
   DEDUCT_ANTISYM, which removes hypotheses from both premises. *)
needs "../proof/worlds.ml";;

let ht_satisfies = new_definition
 `ht_satisfies (u:ht_cosmos) d v h <=>
    !t. t IN h ==> ht_veval u d v [] t = ht_bit u T`;;

let ht_entails = new_definition
 `ht_entails (u:ht_cosmos) m h t <=>
    ht_sorted u m HBoolT t /\
    !d v. m d v /\ ht_satisfies u d v h ==> ht_veval u d v [] t = ht_bit u T`;;

let HT_WORLD_EQUATION = prove
 (`!(u:ht_cosmos) d (v:string#ht_plain_type->A) a l r.
    ht_universe_ok u /\ ht_world u d v ==>
    (ht_veval u d v [] (ht_plain_eq a l r) IN d HBoolT <=>
       ht_veval u d v [] l IN d a /\ ht_veval u d v [] r IN d a) /\
    (ht_veval u d v [] (ht_plain_eq a l r) = ht_bit u T <=>
       ht_veval u d v [] l IN d a /\ ht_veval u d v [] r IN d a /\
       ht_veval u d v [] l = ht_veval u d v [] r)`,
  REWRITE_TAC[ht_plain_eq;ht_veval;ht_world] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_UEQUAL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_BIT_IN] THEN
  UNDISCH_TAC `ht_universe_ok (u:ht_cosmos)` THEN REWRITE_TAC[ht_universe_ok] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM (MP_TAC o SPEC `ht_ubool (u:ht_cosmos)`) THEN ASM_MESON_TAC[HT_BIT_IN]);;

let HT_ENTAILS_EQ = prove
 (`!(u:ht_cosmos) m h a l r. ht_family u m ==>
    (ht_entails u m h (ht_plain_eq a l r) <=>
     ht_sorted u m a l /\ ht_sorted u m a r /\
     !d v. m d v /\ ht_satisfies u d v h ==>
       ht_veval u d v [] l = ht_veval u d v [] r)`,
  REWRITE_TAC[ht_entails;ht_sorted] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a l r. ht_vscope 0 (ht_plain_eq a l r) <=>
    ht_vscope 0 l /\ ht_vscope 0 r` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ht_plain_eq;ht_vscope];ALL_TAC] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_family]) THEN
  ASM_MESON_TAC[HT_WORLD_EQUATION]);;

let HT_SAT_EMPTY = prove
 (`!(u:ht_cosmos) d v. ht_satisfies u d v {}`,
  REWRITE_TAC[ht_satisfies;NOT_IN_EMPTY]);;

let HT_SAT_UNION = prove
 (`!(u:ht_cosmos) d v h k. ht_satisfies u d v (h UNION k) <=>
    ht_satisfies u d v h /\ ht_satisfies u d v k`,
  REWRITE_TAC[ht_satisfies;IN_UNION] THEN MESON_TAC[]);;

let HT_ENTAILS_SUBST = prove
 (`!(u:ht_cosmos) m sigty syms h l sub. ht_family u m /\ ht_entails u m h l /\
     ht_plain_replacements sigty syms sub ==>
     ht_entails u m (IMAGE (ht_view_subst sub) h) (ht_view_subst sub l)`,
  REWRITE_TAC[ht_entails;ht_sorted;ht_satisfies;FORALL_IN_IMAGE;HT_VEVAL_SUBST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HT_VSCOPE_SUBST]; ALL_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_VTERMS_WORLD]);;

let HT_ENTAILS_INST = prove
 (`!(u:ht_cosmos) m h l sub. ht_family u m /\ ht_entails u m h l ==>
     ht_entails u m (IMAGE (ht_view_inst sub) h) (ht_view_inst sub l)`,
  REWRITE_TAC[ht_entails;ht_sorted;ht_satisfies;FORALL_IN_IMAGE;HT_VEVAL_INST;HT_VSCOPE_INST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:ht_plain_type->A->bool) HBoolT = (d o ht_plain_subst sub) HBoolT`
      SUBST1_TAC THENL [REWRITE_TAC[o_THM;ht_plain_subst];ALL_TAC] THEN
    ASM_MESON_TAC[ht_family];
    ASM_MESON_TAC[ht_family]]);;

let HT_ENTAILS_BETA = prove
 (`!(u:ht_cosmos) m x a t b. ht_family u m /\ ht_sorted u m b t ==>
    ht_entails u m {}
      (ht_plain_eq b (HVApp (ht_plain_abs (ht_user x) a t) (HVFree (ht_user x) a)) t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_ENTAILS_EQ;HT_SAT_EMPTY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SORTED_APP THEN EXISTS_TAC `a:ht_plain_type` THEN
    ASM_SIMP_TAC[HT_SORTED_ABS;HT_SORTED_NAME];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ht_world (u:ht_cosmos) d (v:string#ht_plain_type->A)` MP_TAC THENL
   [ASM_MESON_TAC[ht_family];ALL_TAC] THEN
  REWRITE_TAC[ht_world] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_vscope 0 t` ASSUME_TAC THENL [ASM_MESON_TAC[ht_sorted];ALL_TAC] THEN
  UNDISCH_TAC `ht_family (u:ht_cosmos) m` THEN REWRITE_TAC[ht_family;ht_universe_ok] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ht_veval;HT_VEVAL_ABS;VALMOD_REPEAT]);;

let HT_SAT_MODIFY = prove
 (`!(u:ht_cosmos) d v n a z h.
    ht_satisfies u d v h /\ (!t. t IN h ==> ~ht_view_free n a t) ==>
    ht_satisfies u d (((n,a) |-> z) v) h`,
  REWRITE_TAC[ht_satisfies] THEN MESON_TAC[HT_VEVAL_INDEPENDENT]);;

let HT_ULAM_EXT = prove
 (`!(u:ht_cosmos) s f g. ht_universe_ok u /\ ht_usmall u s /\
     (!x. x IN s ==> f x = g x) ==> ht_ulam u s f = ht_ulam u s g`,
  REWRITE_TAC[ht_universe_ok] THEN MESON_TAC[]);;

let HT_ENTAILS_ABS = prove
 (`!(u:ht_cosmos) m h x a b l r.
    ht_family u m /\ ht_entails u m h (ht_plain_eq b l r) /\
    (!t. t IN h ==> ~ht_view_free (ht_user x) a t)
    ==> ht_entails u m h
      (ht_plain_eq (HFunT a b) (ht_plain_abs (ht_user x) a l) (ht_plain_abs (ht_user x) a r))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let fam,rest = CONJ_PAIR th in
    ASSUME_TAC fam THEN MP_TAC rest) THEN
  ASM_SIMP_TAC[HT_ENTAILS_EQ] THEN REPEAT STRIP_TAC THEN
  TRY (MATCH_MP_TAC HT_SORTED_ABS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  SUBGOAL_THEN `ht_vscope 0 l /\ ht_vscope 0 r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_sorted]; ALL_TAC] THEN
  ASM_SIMP_TAC[HT_VEVAL_ABS] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_family];
    ASM_MESON_TAC[ht_family;ht_world]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_MESON_TAC[HT_WORLD_MODIFY;HT_SAT_MODIFY]);;

let HT_BOOLEAN_FACT = prove
 (`!(u:ht_cosmos) x y. x IN ht_ubool u /\ y IN ht_ubool u /\
    (x = ht_bit u T <=> y = ht_bit u T) ==> x = y`,
  REWRITE_TAC[ht_ubool;IN_IMAGE;IN_UNIV] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[BOOL_CASES_AX]);;

let HT_SAT_DELETE = prove
 (`!(u:ht_cosmos) d v h t. ht_satisfies u d v (h DELETE t) /\
    ht_veval u d v [] t = ht_bit u T ==> ht_satisfies u d v h`,
  REWRITE_TAC[ht_satisfies;IN_DELETE] THEN MESON_TAC[]);;

let HT_BOOL_VALUE = prove
 (`!(u:ht_cosmos) m d v l.
    ht_family u m /\ m d v /\ ht_sorted u m HBoolT l ==>
    ht_veval u d v [] l IN ht_ubool u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ht_ubool (u:ht_cosmos) = d HBoolT` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_family;ht_world]; ASM_MESON_TAC[ht_sorted]]);;

let HT_ENTAILS_DEDUCT = prove
 (`!(u:ht_cosmos) m h k l r.
    ht_family u m /\ ht_entails u m h l /\ ht_entails u m k r ==>
    ht_entails u m ((h DELETE r) UNION (k DELETE l)) (ht_plain_eq HBoolT l r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_ENTAILS_EQ;HT_SAT_UNION] THEN
  REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl) o REWRITE_RULE[ht_entails])) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_BOOLEAN_FACT THEN
  EXISTS_TAC `u:ht_cosmos` THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_BOOL_VALUE];
    ASM_MESON_TAC[HT_BOOL_VALUE];
    ASM_MESON_TAC[HT_SAT_DELETE]]);;

let HT_ENTAILS_COMB = prove
 (`!(u:ht_cosmos) m h k f g x y a b.
    ht_family u m /\ ht_entails u m h (ht_plain_eq (HFunT a b) f g) /\
    ht_entails u m k (ht_plain_eq a x y) ==>
    ht_entails u m (h UNION k) (ht_plain_eq b (HVApp f x) (HVApp g y))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let fam,rest = CONJ_PAIR th in
    ASSUME_TAC fam THEN MP_TAC rest) THEN
  ASM_SIMP_TAC[HT_ENTAILS_EQ;HT_SAT_UNION;ht_veval] THEN
  ASM_MESON_TAC[HT_SORTED_APP]);;

let HT_ENTAILS_MP = prove
 (`!(u:ht_cosmos) m h k l r.
    ht_family u m /\ ht_entails u m h (ht_plain_eq HBoolT l r) /\ ht_entails u m k l ==>
    ht_entails u m (h UNION k) r`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let fam,rest = CONJ_PAIR th in
    ASSUME_TAC fam THEN MP_TAC rest) THEN
  ASM_SIMP_TAC[HT_ENTAILS_EQ] THEN REWRITE_TAC[ht_entails;HT_SAT_UNION] THEN MESON_TAC[]);;

let HT_PLAIN_SOUND = prove
 (`!(u:ht_cosmos) m sigty syms facts.
    ht_family u m /\ (!p. facts p ==> ht_entails u m {} p) ==>
    !h p. ht_plain_derives sigty syms facts h p ==> ht_entails u m h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ht_plain_derives_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SIMP_TAC[HT_ENTAILS_EQ] THEN ASM_MESON_TAC[HT_SORTED_GOOD];
    REWRITE_TAC[ht_entails;ht_satisfies;IN_SING] THEN ASM_MESON_TAC[HT_SORTED_GOOD];
    ASM_MESON_TAC[HT_ENTAILS_BETA;HT_SORTED_GOOD];
    ASM_SIMP_TAC[HT_ENTAILS_EQ;HT_SAT_UNION] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_ENTAILS_COMB];
    ASM_MESON_TAC[HT_ENTAILS_ABS];
    ASM_MESON_TAC[HT_ENTAILS_MP];
    ASM_MESON_TAC[HT_ENTAILS_DEDUCT];
    ASM_MESON_TAC[HT_ENTAILS_SUBST];
    ASM_MESON_TAC[HT_ENTAILS_INST]]);;

let HT_ENTAILS_FACT = prove
 (`!(u:ht_cosmos) m p.
    ht_family u m /\ ht_vscope 0 p /\ (!d v. m d v ==> ht_veval u d v [] p = ht_bit u T)
    ==> ht_entails u m {} p`,
  REWRITE_TAC[ht_entails;HT_SAT_EMPTY;ht_sorted] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `d HBoolT = ht_ubool (u:ht_cosmos)` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_family;ht_world];REWRITE_TAC[HT_BIT_IN]]);;

let HT_PLAIN_DERIVATION = prove
 (`!(u:ht_cosmos) m axioms es.
    ht_family u m /\
    (!t. axioms t /\ ht_pgood es t HBoolT ==>
         !d v. m d v ==> ht_veval u d v [] (ht_plain_view t) = ht_bit u T) /\
    (!e p. MEM e es /\ MEM p (ht_pfacts e) ==> ht_entails u m {} p)
    ==> !h p. ht_pderives axioms es h p ==> ht_entails u m h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pderives;ht_pgood] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_PLAIN_SOUND THEN ASM_REWRITE_TAC[ht_authorized] THEN
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC HT_ENTAILS_FACT THEN ASM_REWRITE_TAC[HT_VSCOPE_PLAIN] THEN
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;
