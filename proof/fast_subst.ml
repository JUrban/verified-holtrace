(* The fast path may encounter a variable for the first time in any
   premise, in the optional EQ_MP, or while building results. A judgement
   about an intermediate walk quantifies over every possible final map.
   Only successful steps need to exhibit a completion. *)
needs "../proof/plain_rules.ml";;

let ht_fast_safe = new_definition
 `ht_fast_safe sub x a <=>
    ht_view_subst sub (HVFree x a) = HVFree x a /\
    (!y b. ~(y = x /\ b = a)
           ==> ~ht_view_free x a (ht_view_subst sub (HVFree y b)))`;;

let HT_FAST_CLOSE_UNUSED = prove
 (`!t x a k. ~ht_view_free x a t ==> ht_view_close x a k t = t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_free;ht_view_close;DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

(* Replacing under a passed binder can use exactly the same substitution.
   No injectivity of filter bits or choice of fresh names is involved. *)
let HT_FAST_CLOSE = prove
 (`!t sub x a k. ht_fast_safe sub x a ==>
     ht_view_close x a k (ht_view_subst sub t) =
     ht_view_subst sub (ht_view_close x a k t)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:string`;`b:ht_plain_type`;
      `sub:(ht_plain_tm#ht_plain_tm)list`;`x:string`;`a:ht_plain_type`;`k:num`] THEN
    REWRITE_TAC[ht_fast_safe] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(y:string) = x /\ (b:ht_plain_type) = a` THENL
     [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[ht_view_close] THEN
      REWRITE_TAC[ht_view_subst];
      REWRITE_TAC[ht_view_close] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_FAST_CLOSE_UNUSED THEN ASM_MESON_TAC[]];
    REWRITE_TAC[ht_view_close;ht_view_subst];
    REWRITE_TAC[ht_view_close;ht_view_subst];
    REWRITE_TAC[ht_view_close;ht_view_subst];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_view_close;ht_view_subst];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_view_close;ht_view_subst]]);;

let HT_FAST_SKIP = prove
 (`!t sub. (!x a. ht_view_free x a t ==>
                   ht_view_subst sub (HVFree x a) = HVFree x a)
    ==> ht_view_subst sub t = t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_free;ht_view_subst] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[]);;

let HT_FAST_FREE_IMAGE = prove
 (`!t sub x a. ht_view_free x a (ht_view_subst sub t) ==>
    ?y b. ht_view_free y b t /\ ht_view_free x a (ht_view_subst sub (HVFree y b))`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_subst;ht_view_free] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[]);;

let HT_FAST_LOOKUP = prove
 (`!(sub:(ht_plain_tm#ht_plain_tm)list) v.
     REV_ASSOCD v sub v = v \/ MEM (REV_ASSOCD v sub v,v) sub`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;REV_ASSOCD;MEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

(* This justifies intersecting the filter of a rebuilt body with the
   union of the original abstraction's filter and all value filters. *)
let HT_FAST_FREE_BOUND = prove
 (`!t sub x a. ht_view_free x a (ht_view_subst sub t) ==>
     ht_view_free x a t \/ ?w v. MEM (w,v) sub /\ ht_view_free x a (ht_plain_view w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_FAST_FREE_IMAGE) THEN
  REWRITE_TAC[ht_view_subst] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:string` (X_CHOOSE_THEN `b:ht_plain_type` STRIP_ASSUME_TAC)) THEN
  MP_TAC (SPECL [`sub:(ht_plain_tm#ht_plain_tm)list`;`HVarM y b`] HT_FAST_LOOKUP) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM (fun th ->
      RULE_ASSUM_TAC (REWRITE_RULE[th;ht_plain_view;ht_view_free])) THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
      [`REV_ASSOCD (HVarM y b) sub (HVarM y b)`;`HVarM y b`] THEN ASM_REWRITE_TAC[]]);;

let ht_fast_complete = new_definition
 `ht_fast_complete active fixed passed sub <=>
    (!x a. ~active x a ==> ht_view_subst sub (HVFree x a) = HVFree x a) /\
    (!t v. (t,v) IN fixed ==> ht_view_subst sub (ht_plain_view v) = ht_plain_view t) /\
    (!x a. (x,a) IN passed ==> ht_fast_safe sub x a)`;;

let ht_fast_match = new_definition
 `ht_fast_match active fixed passed p t <=>
    !sub. ht_fast_complete active fixed passed sub ==>
       ht_view_subst sub (ht_plain_view p) = ht_plain_view t`;;

let HT_FAST_EXTEND = prove
 (`!active fixed passed f b p t.
      ht_fast_match active fixed passed p t /\ fixed SUBSET f /\ passed SUBSET b
      ==> ht_fast_match active f b p t`,
  REWRITE_TAC[ht_fast_match;SUBSET] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "walk") STRIP_ASSUME_TAC) THEN GEN_TAC THEN
  REWRITE_TAC[ht_fast_complete] THEN STRIP_TAC THEN USE_THEN "walk" MATCH_MP_TAC THEN
  REWRITE_TAC[ht_fast_complete] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FAST_WALK_SKIP = prove
 (`!active fixed passed p t.
     (!x a. ht_view_free x a (ht_plain_view p) ==> ~active x a) /\
     ht_plain_view p = ht_plain_view t
     ==> ht_fast_match active fixed passed p t`,
  REWRITE_TAC[ht_fast_match;ht_fast_complete] THEN MESON_TAC[HT_FAST_SKIP]);;

let HT_FAST_WALK_VALUE = prove
 (`!active fixed passed p t u.
      (u,p) IN fixed /\ ht_plain_view u = ht_plain_view t ==>
      ht_fast_match active fixed passed p t`,
  REWRITE_TAC[ht_fast_match;ht_fast_complete] THEN MESON_TAC[]);;

let HT_FAST_WALK_APP = prove
 (`!active fixed passed p q t u.
     ht_fast_match active fixed passed p t /\ ht_fast_match active fixed passed q u
     ==> ht_fast_match active fixed passed (HAppM p q) (HAppM t u)`,
  REWRITE_TAC[ht_fast_match;ht_plain_view;ht_view_subst] THEN MESON_TAC[]);;

let HT_FAST_WALK_ABS = prove
 (`!active fixed passed x a p t.
     (x,a) IN passed /\ ht_fast_match active fixed passed p t
     ==> ht_fast_match active fixed passed (HAbsM x a p) (HAbsM x a t)`,
  REWRITE_TAC[ht_fast_match;ht_plain_view;ht_view_subst] THEN
  MESON_TAC[ht_fast_complete;HT_FAST_CLOSE]);;

(* fixed is the graph of the current assignment. Repeated input pairs
   are resolved before any walk. Only the resulting map has to satisfy
   the consistency condition below. *)
let ht_fast_map = new_definition
 `ht_fast_map active sub <=>
    !t v. MEM (t,v) sub ==>
       REV_ASSOCD v sub v = t /\ ?x a. v = HVarM x a /\ active x a`;;

let ht_fast_guard = new_definition
 `ht_fast_guard sub x a <=>
    !t v. MEM (t,v) sub ==>
      if v = HVarM x a then t = v else ~ht_view_free x a (ht_plain_view t)`;;

let HT_FAST_GUARD = prove
 (`!sub x a. ht_fast_guard sub x a ==> ht_fast_safe sub x a`,
  REWRITE_TAC[ht_fast_guard;ht_fast_safe;ht_view_subst] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "guard") THEN CONJ_TAC THENL
   [MP_TAC (SPECL [`sub:(ht_plain_tm#ht_plain_tm)list`;`HVarM x a`] HT_FAST_LOOKUP) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (fun th ->
      USE_THEN "guard" (MP_TAC o C MATCH_MP th))) THEN
    SIMP_TAC[ht_plain_view];
    MAP_EVERY X_GEN_TAC [`y:string`;`b:ht_plain_type`] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`sub:(ht_plain_tm#ht_plain_tm)list`;`HVarM y b`] HT_FAST_LOOKUP) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (fun th ->
      USE_THEN "guard" (MP_TAC o C MATCH_MP th))) THEN
    ASM_REWRITE_TAC[ht_plain_view;ht_view_free;injectivity "ht_plain_tm"]]);;

let HT_FAST_COMPLETE = prove
 (`!active sub passed.
      ht_fast_map active sub /\
      (!x a. (x,a) IN passed ==> ht_fast_guard sub x a)
      ==> ht_fast_complete active (set_of_list sub) passed sub`,
  REWRITE_TAC[ht_fast_complete;ht_fast_map;IN_SET_OF_LIST] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map") ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_view_subst] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (SPECL [`sub:(ht_plain_tm#ht_plain_tm)list`;`HVarM x a`] HT_FAST_LOOKUP) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (fun th ->
      USE_THEN "map" (MP_TAC o C MATCH_MP th))) THEN
    REWRITE_TAC[ht_plain_view;injectivity "ht_plain_tm"] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "map" (MP_TAC o C MATCH_MP th)) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_plain_view;ht_view_subst] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[HT_FAST_GUARD]]);;

let HT_FAST_COMMIT = prove
 (`!active fixed passed p t sub.
     ht_fast_match active fixed passed p t /\
     ht_fast_map active sub /\ fixed SUBSET (set_of_list sub) /\
     (!x a. (x,a) IN passed ==> ht_fast_guard sub x a)
     ==> ht_view_subst sub (ht_plain_view p) = ht_plain_view t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_fast_match active (set_of_list sub) passed p t` MP_TAC THENL
   [MATCH_MP_TAC HT_FAST_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`fixed:(ht_plain_tm#ht_plain_tm)->bool`;`passed:(string#ht_plain_type)->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    REWRITE_TAC[ht_fast_match] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HT_FAST_COMPLETE THEN ASM_REWRITE_TAC[]]);;
