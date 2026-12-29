(* The family of valuations is closed under user variable assignments
   and type instantiation. The typed names in the constant namespace
   cannot be changed by a user variable assignment. *)
needs "../proof/view_semantics.ml";;

let ht_world = new_definition
 `ht_world (u:ht_cosmos) d (v:string#ht_plain_type->A) <=>
    (!a. ht_usmall u (d a)) /\
    d HBoolT = ht_ubool u /\
    (!a b. d (HFunT a b) = ht_uspace u (d a) (d b)) /\
    (!n a. v (n,a) IN d a)`;;

let ht_family = new_definition
 `ht_family (u:ht_cosmos) m <=>
    ht_universe_ok u /\
    (!d v. m d v ==> ht_world u d v) /\
    (!d v w. m d v /\ (!n a. w (n,a) IN d a) /\
             (!n a. ~(?x. n = ht_user x) ==> w (n,a) = v (n,a)) ==> m d w) /\
    (!d v sub. m d v ==>
       m (d o ht_plain_subst sub) (\p. v (FST p,ht_plain_subst sub (SND p))))`;;

let ht_sorted = new_definition
 `ht_sorted (u:ht_cosmos) m a t <=>
    ht_vscope 0 t /\ !d v. m d v ==> ht_veval u d v [] t IN d a`;;

let HT_WORLD_MODIFY = prove
 (`!(u:ht_cosmos) m d v x a z. ht_family u m /\ m d v /\ z IN d a ==>
      m d (((ht_user x,a) |-> z) v)`,
  REWRITE_TAC[ht_family] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> if length(fst(strip_forall(concl th))) = 3 then
    MATCH_MP_TAC th else failwith "not the extension rule") THEN
  EXISTS_TAC `v:string#ht_plain_type->A` THEN
  ASM_REWRITE_TAC[VALMOD;PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[ht_world]);;

let HT_SORTED_APP = prove
 (`!(u:ht_cosmos) m a b f x. ht_family u m /\ ht_sorted u m (HFunT a b) f /\
      ht_sorted u m a x ==> ht_sorted u m b (HVApp f x)`,
  REWRITE_TAC[ht_family;ht_sorted;ht_vscope;ht_veval] THEN REPEAT STRIP_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN MATCH_MP_TAC HT_UAPP_IN THEN EXISTS_TAC `(d:ht_plain_type->A->bool) a` THEN
  ASM_MESON_TAC[ht_world]);;

let HT_SORTED_ABS = prove
 (`!(u:ht_cosmos) m a b x t. ht_family u m /\ ht_sorted u m b t ==>
      ht_sorted u m (HFunT a b) (ht_plain_abs (ht_user x) a t)`,
  REWRITE_TAC[ht_sorted] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ht_plain_abs;ht_vscope] THEN ASM_SIMP_TAC[HT_VSCOPE_CLOSE];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_VEVAL_ABS] THEN
  SUBGOAL_THEN `d (HFunT a b) = ht_uspace (u:ht_cosmos) (d a) (d b)` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_family;ht_world]; ALL_TAC] THEN
  MATCH_MP_TAC HT_USPACE_IN THEN BETA_TAC THEN ASM_MESON_TAC[HT_WORLD_MODIFY]);;

let HT_SORTED_NAME = prove
 (`!(u:ht_cosmos) m x a. ht_family u m ==> ht_sorted u m a (HVFree x a)`,
  REWRITE_TAC[ht_sorted;ht_vscope;ht_veval] THEN MESON_TAC[ht_family;ht_world]);;

let HT_WORLD_FOUNDATION = prove
 (`!(u:ht_cosmos) d (v:string#ht_plain_type->A) a. ht_universe_ok u /\ ht_world u d v ==>
    ht_uequal u (d a) IN d (HFunT a (HFunT a HBoolT)) /\
    ht_uselect u (d a) IN d (HFunT (HFunT a HBoolT) a)`,
  REWRITE_TAC[ht_world] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_UEQUAL_IN;HT_USELECT_IN]);;

let HT_SORTED_PLAIN = prove
 (`!(u:ht_cosmos) m sigty syms. ht_family u m ==> !t a.
    ht_plain_has_type t a ==> ht_plain_language sigty syms t ==>
    ht_sorted u m a (ht_plain_view t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_has_type_INDUCT THEN
  REWRITE_TAC[ht_plain_language;ht_plain_view;GSYM ht_plain_abs] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ASM_SIMP_TAC[HT_SORTED_NAME];
    REWRITE_TAC[ht_sorted;ht_vscope;ht_veval] THEN ASM_MESON_TAC[HT_WORLD_FOUNDATION;ht_family];
    REWRITE_TAC[ht_sorted;ht_vscope;ht_veval] THEN ASM_MESON_TAC[HT_WORLD_FOUNDATION;ht_family];
    ASM_MESON_TAC[HT_SORTED_APP];
    ASM_MESON_TAC[HT_SORTED_ABS]]);;

let HT_SORTED_GOOD = prove
 (`!(u:ht_cosmos) m sigty syms t a. ht_family u m /\ ht_plain_good sigty syms t a ==>
    ht_sorted u m a (ht_plain_view t)`,
  MESON_TAC[ht_plain_good;HT_SORTED_PLAIN]);;

let HT_VTERMS_HIT = prove
 (`!(sub:(ht_plain_tm#ht_plain_tm)list) t. REV_ASSOCD t sub t = t \/ MEM (REV_ASSOCD t sub t,t) sub`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;REV_ASSOCD;MEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_VTERMS_SLOT = prove
 (`!(u:ht_cosmos) m sigty syms d v sub n a.
    ht_family u m /\ m d v /\ ht_plain_replacements sigty syms sub ==>
    ht_vterms u d v sub (n,a) IN d a /\
    (~(?x. n = ht_user x) ==> ht_vterms u d v sub (n,a) = v (n,a))`,
  REWRITE_TAC[ht_vterms;FST;SND;ht_plain_replacements] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MP_TAC (SPECL [`sub:(ht_plain_tm#ht_plain_tm)list`;`HVarM n a`] HT_VTERMS_HIT) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [REWRITE_TAC[ht_plain_view;ht_veval] THEN ASM_MESON_TAC[ht_family;ht_world];
    FIRST_ASSUM (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[injectivity "ht_plain_tm"] THEN STRIP_TAC THEN
    ASM_MESON_TAC[HT_SORTED_GOOD;ht_sorted]]);;

let HT_VTERMS_WORLD = prove
 (`!(u:ht_cosmos) m sigty syms d v sub.
    ht_family u m /\ m d v /\ ht_plain_replacements sigty syms sub ==>
    m d (ht_vterms u d v sub)`,
  MESON_TAC[HT_VTERMS_SLOT;ht_family]);;
