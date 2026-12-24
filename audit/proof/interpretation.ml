(* The family of all typed valuations compatible with an operator
   interpretation and a value for every typed constant name. *)
needs "../proof/sorts.ml";;

let ht_assigns = new_definition
 `ht_assigns (u:ht_cosmos) ops c rho d v <=>
    d = ht_domain u o ht_sortof ops rho /\
    (!n a. v (n,a) IN d a) /\
    (!n a. v (ht_const n,a) = c n (ht_sortof ops rho a))`;;

let ht_valuations = new_definition
 `ht_valuations (u:ht_cosmos) ops c d v <=> ?rho. ht_assigns u ops c rho d v`;;

let HT_ASSIGNS_WORLD = prove
 (`!(u:ht_cosmos) ops c rho d v.
    ht_universe_ok u /\ ht_assigns u ops c rho d v ==> ht_world u d v`,
  REWRITE_TAC[ht_assigns;ht_world] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[o_THM;HT_DOMAIN_SMALL;ht_sortof;ht_domain]);;

let HT_ASSIGNS_MODIFY = prove
 (`!(u:ht_cosmos) ops c rho d v w.
    ht_assigns u ops c rho d v /\ (!n a. w (n,a) IN d a) /\
    (!n a. ~(?x. n = ht_user x) ==> w (n,a) = v (n,a)) ==>
    ht_assigns u ops c rho d w`,
  REWRITE_TAC[ht_assigns] THEN MESON_TAC[HT_NAMESPACES]);;

let HT_ASSIGNS_INSTANCE = prove
 (`!(u:ht_cosmos) ops c rho d v sub.
    ht_assigns u ops c rho d v ==>
    ht_assigns u ops c (\x. ht_sortof ops rho (ht_plain_subst sub (HVarT x)))
      (d o ht_plain_subst sub)
      (\p. v (FST p,ht_plain_subst sub (SND p)))`,
  REWRITE_TAC[ht_assigns;FST;SND;o_THM] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM;o_THM] THEN ONCE_REWRITE_TAC[GSYM (CONJUNCT1(SPEC_ALL HT_SORT_SUBST))] THEN REWRITE_TAC[];
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM (CONJUNCT1(SPEC_ALL HT_SORT_SUBST))] THEN REWRITE_TAC[]]);;

let HT_VALUATIONS_FAMILY = prove
 (`!(u:ht_cosmos) ops c. ht_universe_ok u ==> ht_family u (ht_valuations u ops c)`,
  REWRITE_TAC[ht_family;ht_valuations] THEN
  MESON_TAC[HT_ASSIGNS_WORLD;HT_ASSIGNS_MODIFY;HT_ASSIGNS_INSTANCE]);;

let ht_sort_values = new_definition
 `ht_sort_values (u:ht_cosmos) c <=> !n:string. !s. c n s IN ht_domain u s`;;

let ht_pick = new_definition
 `ht_pick (u:ht_cosmos) s = @x. x IN ht_domain u s`;;

let HT_PICK = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u ==> ht_pick u s IN ht_domain u s`,
  REWRITE_TAC[ht_pick] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN ht_domain (u:ht_cosmos) s` (ACCEPT_TAC o SELECT_RULE) THEN
  REWRITE_TAC[MEMBER_NOT_EMPTY] THEN MP_TAC (SPECL [`u:ht_cosmos`;`s:A ht_sort`] (REWRITE_RULE[RIGHT_IMP_FORALL_THM] HT_DOMAIN_SMALL)) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM (MP_TAC o CONJUNCT1 o REWRITE_RULE[ht_universe_ok]) THEN
  MESON_TAC[]);;

let ht_world_name = new_definition
 `ht_world_name (u:ht_cosmos) c n s =
    if ?x. n = ht_const x then c (@x. n = ht_const x) s else ht_pick u s`;;

let HT_WORLD_NAME = prove
 (`!(u:ht_cosmos) c n s. ht_world_name u c (ht_const n) s = c n s`,
  REWRITE_TAC[ht_world_name;HT_NAMESPACES] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(@x:string. n = x) = n` SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[];COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

let ht_defaults = new_definition
 `ht_defaults (u:ht_cosmos) ops c rho =
   \p. ht_world_name u c (FST p) (ht_sortof ops rho (SND p))`;;

let HT_DEFAULTS = prove
 (`!(u:ht_cosmos) ops c rho. ht_universe_ok u /\ ht_sort_values u c ==>
    ht_assigns u ops c rho (ht_domain u o ht_sortof ops rho) (ht_defaults u ops c rho)`,
  REWRITE_TAC[ht_sort_values;ht_assigns;ht_defaults;FST;SND;HT_WORLD_NAME;o_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_world_name] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[HT_PICK]);;

let HT_VALUATIONS_INHABITED = prove
 (`!(u:ht_cosmos) ops c. ht_universe_ok u /\ ht_sort_values u c ==>
    ?d v. ht_valuations u ops c d v`,
  REWRITE_TAC[ht_valuations] THEN MESON_TAC[HT_DEFAULTS]);;

let ht_mean = new_definition
 `ht_mean (u:ht_cosmos) ops c rho t =
    ht_veval u (ht_domain u o ht_sortof ops rho)
      (ht_defaults u ops c rho) [] (ht_plain_view t)`;;

let HT_WORLD_NAME_OTHER = prove
 (`!(u:ht_cosmos) c x s. ht_world_name u c (ht_user x) s = ht_pick u s`,
  REWRITE_TAC[ht_world_name;HT_NAMESPACES]);;

let HT_VFREE_NAMES = prove
 (`!t sigty syms. ht_plain_language sigty syms t ==>
    !n a. ht_view_free n a (ht_plain_view t) ==>
       (?x. n = ht_user x) \/ (?x. n = ht_const x)`,
  SUBGOAL_THEN `!t n a x b k.
    ht_view_free n a (ht_view_close x b k t) ==> ht_view_free n a t` ASSUME_TAC THENL
   [MATCH_MP_TAC ht_view_tm_INDUCT THEN REWRITE_TAC[ht_view_free;ht_view_close] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY (COND_CASES_TAC THEN REWRITE_TAC[ht_view_free]) THEN
    MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN REWRITE_TAC[ht_plain_language;ht_view_free;ht_plain_view] THEN
  ASM_MESON_TAC[]);;

let HT_MEAN_CLOSED = prove
 (`!(u:ht_cosmos) ops c rho d v t sigty syms.
     ht_plain_language sigty syms t /\ ht_pclosed t /\ ht_assigns u ops c rho d v ==>
     ht_veval u d v [] (ht_plain_view t) = ht_mean u ops c rho t`,
  REWRITE_TAC[ht_mean;ht_assigns;ht_pclosed] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VEVAL_AGREE THEN
  REWRITE_TAC[ht_defaults;FST;SND] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. x = ht_const n` (CHOOSE_THEN SUBST1_TAC) THENL
   [ASM_MESON_TAC[HT_VFREE_NAMES];ASM_REWRITE_TAC[HT_WORLD_NAME]]);;
