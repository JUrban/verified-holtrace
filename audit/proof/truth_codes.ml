(* The interpretations of the pinned logical constants as operations
   on function codes. A predicate is true exactly at arguments where
   application gives the code for true. *)
needs "../proof/pin_eval.ml";;

let HT_UBOOL_SMALL = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==> ht_usmall u (ht_ubool u)`,
  SIMP_TAC[ht_universe_ok]);;

let HT_USPACE_SMALL = prove
 (`!(u:ht_cosmos) s t.
     ht_universe_ok u /\ ht_usmall u s /\ ht_usmall u t ==> ht_usmall u (ht_uspace u s t)`,
  SIMP_TAC[ht_universe_ok]);;

let HT_BIT_EQ = prove
 (`!(u:ht_cosmos) p q. ht_universe_ok u ==> (ht_bit u p = ht_bit u q <=> (p <=> q))`,
  SIMP_TAC[ht_universe_ok]);;

let HT_UAPP = prove
 (`!(u:ht_cosmos) s f x. ht_universe_ok u /\ ht_usmall u s /\ x IN s ==>
     ht_uapp u (ht_ulam u s f) x = f x`,
  SIMP_TAC[ht_universe_ok]);;

let HT_ULAM_EQ = prove
 (`!(u:ht_cosmos) s f g. ht_universe_ok u /\ ht_usmall u s ==>
     (ht_ulam u s f = ht_ulam u s g <=> !x. x IN s ==> f x = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o AP_TERM `\z:A. ht_uapp (u:ht_cosmos) z x` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[HT_UAPP];
    ASM_MESON_TAC[HT_ULAM_EXT]]);;

let HT_ETA_CODE = prove
 (`!(u:ht_cosmos) s t p.
    ht_universe_ok u /\ ht_usmall u s /\ p IN ht_uspace u s t
    ==> ht_ulam u s (\x. ht_uapp u p x) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_uspace;IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC[HT_UAPP]);;

let ht_uall = new_definition
 `ht_uall (u:ht_cosmos) s = ht_ulam u (ht_uspace u s (ht_ubool u))
     (\p. ht_bit u (!x. x IN s ==> ht_uapp u p x = ht_bit u T))`;;

let ht_uexists = new_definition
 `ht_uexists (u:ht_cosmos) s = ht_ulam u (ht_uspace u s (ht_ubool u))
     (\p. ht_bit u (?x. x IN s /\ ht_uapp u p x = ht_bit u T))`;;

let ht_uand = new_definition
 `ht_uand (u:ht_cosmos) = ht_ulam u (ht_ubool u) (\p. ht_ulam u (ht_ubool u)
    (\q. ht_bit u (p = ht_bit u T /\ q = ht_bit u T)))`;;

let ht_uimp = new_definition
 `ht_uimp (u:ht_cosmos) = ht_ulam u (ht_ubool u) (\p. ht_ulam u (ht_ubool u)
    (\q. ht_bit u (p = ht_bit u T ==> q = ht_bit u T)))`;;

let ht_unot = new_definition
 `ht_unot (u:ht_cosmos) = ht_ulam u (ht_ubool u) (\p. ht_bit u (~(p = ht_bit u T)))`;;

let ht_usimps = [HT_DOMAIN_SMALL;HT_UBOOL_SMALL;HT_USPACE_SMALL;HT_BIT_IN;
                 HT_BIT_EQ;HT_UAPP;HT_UEQUAL];;

let HT_UALL_LAM = prove
 (`!(u:ht_cosmos) s f. ht_universe_ok u /\ ht_usmall u s /\
    (!x. x IN s ==> f x IN ht_ubool u) ==>
    ht_uapp u (ht_uall u s) (ht_ulam u s f) =
     ht_bit u (!x. x IN s ==> f x = ht_bit u T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ht_uall;HT_USPACE_IN;HT_UAPP;
    HT_USPACE_SMALL;HT_UBOOL_SMALL]);;

let HT_UEXISTS_LAM = prove
 (`!(u:ht_cosmos) s f. ht_universe_ok u /\ ht_usmall u s /\
    (!x. x IN s ==> f x IN ht_ubool u) ==>
    ht_uapp u (ht_uexists u s) (ht_ulam u s f) =
     ht_bit u (?x. x IN s /\ f x = ht_bit u T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ht_uexists;HT_USPACE_IN;HT_UAPP;
    HT_USPACE_SMALL;HT_UBOOL_SMALL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_CASES_TAC `(x:A) IN s` THEN ASM_SIMP_TAC[HT_UAPP]);;

let HT_CODE_TRUE = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
    ht_uapp u (ht_uapp u (ht_uequal u (ht_uspace u (ht_ubool u) (ht_ubool u)))
      (ht_ulam u (ht_ubool u) (\x. x))) (ht_ulam u (ht_ubool u) (\x. x)) =
    ht_bit u T`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC (HT_USPACE_IN::ht_usimps));;

let HT_CODE_ALL = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u /\ ht_usmall u s ==>
    ht_ulam u (ht_uspace u s (ht_ubool u))
     (\p. ht_uapp u (ht_uapp u (ht_uequal u (ht_uspace u s (ht_ubool u))) p)
       (ht_ulam u s (\x. ht_bit u T))) = ht_uall u s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_uall] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC (HT_USPACE_IN::ht_usimps) THEN
  GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_THEN `x IN ht_uspace (u:ht_cosmos) s (ht_ubool u)`
    (MP_TAC o REWRITE_RULE[ht_uspace;IN_ELIM_THM]) THEN
  DISCH_THEN (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC (HT_ULAM_EQ::ht_usimps));;

let ht_ubin = new_definition
 `ht_ubin (u:ht_cosmos) = ht_uspace u (ht_ubool u) (ht_uspace u (ht_ubool u) (ht_ubool u))`;;

let ht_bpair = new_definition
 `ht_bpair (u:ht_cosmos) p q =
    ht_ulam u (ht_ubin u) (\f. ht_uapp u (ht_uapp u f p) q)`;;

let HT_BPAIR_IN = prove
 (`!(u:ht_cosmos) p q. ht_universe_ok u /\ p IN ht_ubool u /\ q IN ht_ubool u ==>
    ht_bpair u p q IN ht_uspace u (ht_ubin u) (ht_ubool u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_bpair;ht_ubin] THEN
  MATCH_MP_TAC HT_USPACE_IN THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (SPEC `ht_ubool (u:ht_cosmos)` (SPEC `u:ht_cosmos` HT_UAPP_IN)) THEN
  ASM_SIMP_TAC ht_usimps THEN
  MATCH_MP_TAC (SPEC `ht_ubool (u:ht_cosmos)` (SPEC `u:ht_cosmos` HT_UAPP_IN)) THEN
  ASM_SIMP_TAC ht_usimps);;

let HT_BPAIR_EQ = prove
 (`!(u:ht_cosmos) p q r s.
    ht_universe_ok u /\ p IN ht_ubool u /\ q IN ht_ubool u /\
    r IN ht_ubool u /\ s IN ht_ubool u ==>
    (ht_bpair u p q = ht_bpair u r s <=> p = r /\ q = s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [ALL_TAC;MESON_TAC[]] THEN
  SUBGOAL_THEN `ht_usmall (u:ht_cosmos) (ht_ubin u)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_ubin] THEN ASM_SIMP_TAC ht_usimps;ALL_TAC] THEN
  REWRITE_TAC[ht_bpair] THEN ASM_SIMP_TAC[HT_ULAM_EQ] THEN REWRITE_TAC[ht_ubin] THEN
  DISCH_THEN (fun th -> CONJ_TAC THENL
   [MP_TAC (SPEC `ht_ulam (u:ht_cosmos) (ht_ubool u)
        (\x. ht_ulam u (ht_ubool u) (\y. x))` th);
    MP_TAC (SPEC `ht_ulam (u:ht_cosmos) (ht_ubool u)
        (\x. ht_ulam u (ht_ubool u) (\y. y))` th)]) THEN
  ASM_SIMP_TAC (HT_USPACE_IN::ht_usimps));;

let HT_CODE_AND = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
   ht_ulam u (ht_ubool u) (\p. ht_ulam u (ht_ubool u)
    (\q. ht_uapp u (ht_uapp u (ht_uequal u (ht_uspace u (ht_ubin u) (ht_ubool u)))
      (ht_bpair u p q)) (ht_bpair u (ht_bit u T) (ht_bit u T)))) = ht_uand u`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_uand] THEN
  SUBGOAL_THEN `ht_usmall (u:ht_cosmos) (ht_ubin u)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_ubin] THEN ASM_SIMP_TAC ht_usimps;ALL_TAC] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_ULAM_EXT THEN
  ASM_SIMP_TAC (HT_BPAIR_IN::HT_BPAIR_EQ::ht_usimps));;

let HT_CODE_IMP = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
   ht_ulam u (ht_ubool u) (\p. ht_ulam u (ht_ubool u)
    (\q. ht_uapp u (ht_uapp u (ht_uequal u (ht_ubool u))
      (ht_uapp u (ht_uapp u (ht_uand u) p) q)) p)) = ht_uimp u`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_uimp] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_ULAM_EXT THEN
  ASM_SIMP_TAC (ht_uand::ht_usimps) THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`x:A`] HT_BOOLEAN_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o RAND_CONV) [th]) THEN ASM_SIMP_TAC[HT_BIT_EQ] THEN MESON_TAC[]);;

let HT_CODE_FALSE = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
   ht_uapp u (ht_uall u (ht_ubool u)) (ht_ulam u (ht_ubool u) (\p. p)) = ht_bit u F`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC (HT_UALL_LAM::ht_usimps) THEN
  DISCH_THEN (MP_TAC o SPEC `ht_bit (u:ht_cosmos) F`) THEN ASM_SIMP_TAC ht_usimps);;

let HT_CODE_NOT = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
   ht_ulam u (ht_ubool u) (\p.
      ht_uapp u (ht_uapp u (ht_uimp u) p) (ht_bit u F)) = ht_unot u`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_unot] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC (ht_uimp::ht_usimps));;

let HT_UAPP_BOOL = prove
 (`!(u:ht_cosmos) s p. ht_universe_ok u /\ ht_usmall u s /\
    p IN ht_uspace u s (ht_ubool u) ==>
    !x. x IN s ==> ht_uapp u p x IN ht_ubool u`,
  MESON_TAC[HT_UAPP_IN]);;

let HT_EXISTS_BOOL = prove
 (`!(u:ht_cosmos) s p. ht_universe_ok u ==>
    ((!q. q IN ht_ubool u ==>
       ((!x. x IN s ==> (p x ==> q = ht_bit u T)) ==> q = ht_bit u T)) <=>
      ?x:B. x IN s /\ p x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC o SPEC `ht_bit (u:ht_cosmos) F`) THEN
    ASM_SIMP_TAC ht_usimps THEN MESON_TAC[];MESON_TAC[]]);;

let HT_UALL_TEST = prove
 (`!(u:ht_cosmos) s f P. ht_universe_ok u /\ ht_usmall u s /\
    (!x. x IN s ==> f x = ht_bit u (P x)) ==>
    ht_uapp u (ht_uall u s) (ht_ulam u s f) = ht_bit u (!x. x IN s ==> P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ulam (u:ht_cosmos) s f = ht_ulam u s (\x. ht_bit u (P x))` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC[];ASM_SIMP_TAC (HT_UALL_LAM::ht_usimps)]);;

let HT_UEXISTS_TEST = prove
 (`!(u:ht_cosmos) s f P. ht_universe_ok u /\ ht_usmall u s /\
    (!x. x IN s ==> f x = ht_bit u (P x)) ==>
    ht_uapp u (ht_uexists u s) (ht_ulam u s f) = ht_bit u (?x. x IN s /\ P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ulam (u:ht_cosmos) s f = ht_ulam u s (\x. ht_bit u (P x))` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC[];ASM_SIMP_TAC (HT_UEXISTS_LAM::ht_usimps)]);;

let HT_CODE_EXISTS = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u /\ ht_usmall u s ==>
    ht_ulam u (ht_uspace u s (ht_ubool u))
     (\p. ht_uapp u (ht_uall u (ht_ubool u))
       (ht_ulam u (ht_ubool u)
         (\q. ht_uapp u (ht_uapp u (ht_uimp u) (ht_uapp u (ht_uall u s)
             (ht_ulam u s (\x. ht_uapp u (ht_uapp u (ht_uimp u) (ht_uapp u p x)) q)))) q))) =
     ht_uexists u s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_uexists] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC ht_usimps THEN
  X_GEN_TAC `p:A` THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`s:A->bool`;`p:A`] HT_UAPP_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!q. q IN ht_ubool (u:ht_cosmos) ==>
    ht_uapp u (ht_uall u s)
     (ht_ulam u s (\x. ht_uapp u (ht_uapp u (ht_uimp u) (ht_uapp u p x)) q)) =
    ht_bit u (!x. x IN s ==> (ht_uapp u p x = ht_bit u T ==> q = ht_bit u T))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC (HT_UALL_LAM::ht_uimp::ht_usimps);
    ALL_TAC] THEN
  MP_TAC (ISPECL [`u:ht_cosmos`;`s:A->bool`;
      `\x:A. ht_uapp (u:ht_cosmos) p x = ht_bit u T`] HT_EXISTS_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HT_UALL_TEST THEN BETA_TAC THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN ASM_SIMP_TAC (ht_uimp::ht_usimps));;
