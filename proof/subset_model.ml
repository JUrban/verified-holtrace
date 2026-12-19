(* Interpret a new type by a nonempty subset of its representation
   domain. Abstraction is the identity on the subset, with a chosen
   default on all other inputs. Representation is inclusion. *)
needs "../proof/entails.ml";;

let ht_usubset = new_definition
 `ht_usubset (u:ht_cosmos) b p = {x | x IN b /\ ht_uapp u p x = ht_bit u T}`;;

let ht_uabs = new_definition
 `ht_uabs (u:ht_cosmos) b s = ht_ulam u b (\y. if y IN s then y else @x. x IN s)`;;

let ht_urep = new_definition
 `ht_urep (u:ht_cosmos) s = ht_ulam u s (\x. x)`;;

let HT_SUBSET_SMALL = prove
 (`!(u:ht_cosmos) b p w. ht_universe_ok u /\ ht_usmall u b /\
    w IN b /\ ht_uapp u p w = ht_bit u T ==> ht_usmall u (ht_usubset u b p)`,
  REWRITE_TAC[ht_universe_ok;ht_usubset] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> if length(fst(strip_forall(concl th))) = 2 && is_imp(snd(strip_forall(concl th)))
     then MATCH_MP_TAC th else failwith "subset") THEN
  EXISTS_TAC `b:A->bool` THEN ASM_REWRITE_TAC[SUBSET;IN_ELIM_THM;GSYM MEMBER_NOT_EMPTY] THEN
  ASM_MESON_TAC[]);;

let HT_SUBSET_MAPS = prove
 (`!(u:ht_cosmos) b s. ht_universe_ok u /\ ht_usmall u s /\ s SUBSET b ==>
     ht_uabs u b s IN ht_uspace u b s /\
     ht_urep u s IN ht_uspace u s b`,
  REWRITE_TAC[ht_universe_ok;SUBSET;ht_uabs;ht_urep] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_USPACE_IN THEN BETA_TAC THEN REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN W(fun (_,g) ->
      SUBGOAL_THEN (mk_exists(dest_abs(rand(lhand g)))) (ACCEPT_TAC o SELECT_RULE)) THEN
    ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    ASM_MESON_TAC[]]);;

let HT_SUBSET_LEFT = prove
 (`!(u:ht_cosmos) b s x. ht_universe_ok u /\ ht_usmall u b /\ ht_usmall u s /\
     s SUBSET b /\ x IN s ==> ht_uapp u (ht_uabs u b s) (ht_uapp u (ht_urep u s) x) = x`,
  REWRITE_TAC[ht_universe_ok;SUBSET;ht_uabs;ht_urep] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let HT_SUBSET_RIGHT = prove
 (`!(u:ht_cosmos) b s y. ht_universe_ok u /\ ht_usmall u b /\ ht_usmall u s /\
     s SUBSET b /\ y IN b ==>
     (ht_uapp u (ht_urep u s) (ht_uapp u (ht_uabs u b s) y) = y <=> y IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_uapp u (ht_uabs u b s) y IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_SUBSET_MAPS;HT_UAPP_IN];ALL_TAC] THEN
  UNDISCH_TAC `ht_universe_ok (u:ht_cosmos)` THEN REWRITE_TAC[ht_universe_ok;ht_urep] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN EQ_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC THEN ASM_SIMP_TAC[ht_uabs]]);;

let HT_BOOLEAN_IN = prove
 (`!(u:ht_cosmos) y. y IN ht_ubool u ==> y = ht_bit u (y = ht_bit u T)`,
  REWRITE_TAC[ht_ubool;IN_IMAGE;IN_UNIV] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:bool` SUBST1_TAC) THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[] THEN ASM_CASES_TAC `ht_bit (u:ht_cosmos) F = ht_bit u T` THEN ASM_REWRITE_TAC[]);;

let HT_SUBSET_PREDICATE = prove
 (`!(u:ht_cosmos) b s p y.
    ht_universe_ok u /\ ht_usmall u b /\ ht_usmall u s /\
    s = ht_usubset u b p /\ p IN ht_uspace u b (ht_ubool u) /\ y IN b ==>
    ht_uapp u p y =
    ht_uapp u (ht_uapp u (ht_uequal u b)
      (ht_uapp u (ht_urep u s) (ht_uapp u (ht_uabs u b s) y))) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_usubset;SUBSET;IN_ELIM_THM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `y IN s <=> ht_uapp (u:ht_cosmos) p y = ht_bit u T` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_usubset;IN_ELIM_THM];ALL_TAC] THEN
  UNDISCH_TAC `s = ht_usubset (u:ht_cosmos) b p` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`b:A->bool`;`s:A->bool`] HT_SUBSET_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_uapp u (ht_urep u s) (ht_uapp u (ht_uabs u b s) y) IN (b:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_UAPP_IN];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_UEQUAL;HT_SUBSET_RIGHT] THEN
  ASM_REWRITE_TAC[ht_usubset;IN_ELIM_THM] THEN
  MATCH_MP_TAC HT_BOOLEAN_IN THEN ASM_MESON_TAC[HT_UAPP_IN]);;

let ht_uentry = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_uentry (u:ht_cosmos) d v (HPDefine n ty t) <=>
     v (ht_const n,ty) = ht_veval u d v [] (ht_plain_view t)) /\
  (ht_uentry u d v (HPSubset n k a r vs b p) <=>
     let t = HAppT k (MAP HVarT vs) in
     let pred = ht_veval u d v [] (ht_plain_view p) in
       pred IN ht_uspace u (d b) (ht_ubool u) /\
       d t = ht_usubset u (d b) pred /\
       v (ht_const a,HFunT b t) = ht_uabs u (d b) (d t) /\
       v (ht_const r,HFunT t b) = ht_urep u (d t))`;;

let HT_WORLD_IDENT = prove
 (`!(u:ht_cosmos) d (v:string#ht_plain_type->A) a l r.
    ht_universe_ok u /\ ht_world u d v /\
    (ht_veval u d v [] l IN d a \/ ht_veval u d v [] r IN d a) /\
    ht_veval u d v [] l = ht_veval u d v [] r ==>
    ht_veval u d v [] (ht_plain_eq a l r) = ht_bit u T`,
  MESON_TAC[HT_WORLD_EQUATION]);;

let HT_SUBSET_FACTS = prove
 (`!(u:ht_cosmos) d (v:string#ht_plain_type->A) n k a r vs b p.
     ht_universe_ok u /\ ht_world u d v /\ ht_uentry u d v (HPSubset n k a r vs b p)
     ==> !t. MEM t (ht_pfacts (HPSubset n k a r vs b p)) ==>
         ht_veval u d v [] t = ht_bit u T`,
  REWRITE_TAC[ht_uentry;ht_pfacts;ht_pbijections;LET_DEF;LET_END_DEF;FST;SND;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d (HAppT k (MAP HVarT vs)) SUBSET (d b:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_usubset;SUBSET;IN_ELIM_THM] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> if is_conj (concl(REWRITE_RULE[ht_world] th))
    then STRIP_ASSUME_TAC (REWRITE_RULE[ht_world] th) else failwith "world") THEN
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN MATCH_MP_TAC HT_WORLD_IDENT THEN
  REWRITE_TAC[ht_veval] THENL
   [ASM_MESON_TAC[HT_SUBSET_LEFT];
    SUBGOAL_THEN `ht_uapp u (ht_veval u d v [] (ht_plain_view p)) (v (ht_user "r",b))
                    IN (d HBoolT:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_UAPP_IN];ALL_TAC] THEN
    REWRITE_TAC[ht_plain_eq;ht_veval] THEN ASM_MESON_TAC[HT_SUBSET_PREDICATE]]);;

let HT_UENTRY_FACTS = prove
 (`!(u:ht_cosmos) d (v:string#ht_plain_type->A) e.
    ht_universe_ok u /\ ht_world u d v /\ ht_uentry u d v e ==>
    !t. MEM t (ht_pfacts e) ==> ht_veval u d v [] t = ht_bit u T`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `e:ht_plain_entry` (cases "ht_plain_entry")) THENL
   [REWRITE_TAC[ht_uentry;ht_pfacts;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC HT_WORLD_IDENT THEN
    REWRITE_TAC[ht_veval] THEN ASM_MESON_TAC[ht_world];
    REWRITE_TAC[HT_SUBSET_FACTS] THEN MESON_TAC[HT_SUBSET_FACTS]]);;

let HT_PFACTS_SCOPE = prove
 (`!e t. MEM t (ht_pfacts e) ==> ht_vscope 0 t`,
  MATCH_MP_TAC ht_plain_entry_INDUCT THEN
  REWRITE_TAC[ht_pfacts;ht_pbijections;LET_DEF;LET_END_DEF;FST;SND;MEM;ht_plain_eq] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_vscope;HT_VSCOPE_PLAIN]);;

let ht_models = new_definition
 `ht_models (u:ht_cosmos) m axioms es <=>
    ht_family u m /\
    (!d v. m d v ==> !e. MEM e es ==> ht_uentry u d v e) /\
    (!t. axioms t /\ ht_pgood es t HBoolT ==>
         !d v. m d v ==> ht_veval u d v [] (ht_plain_view t) = ht_bit u T)`;;

let HT_MODEL_SOUND = prove
 (`!(u:ht_cosmos) m axioms es.
    ht_models u m axioms es ==>
    !h p. ht_pderives axioms es h p ==> ht_entails u m h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_models] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_PLAIN_DERIVATION THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_ENTAILS_FACT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_PFACTS_SCOPE];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_UENTRY_FACTS;ht_family]);;

let HT_MODEL_CLOSED = prove
 (`!(u:ht_cosmos) m axioms es p.
    ht_models u m axioms es /\ ht_pderives axioms es {} p ==>
    !d v. m d v ==> ht_veval u d v [] p = ht_bit u T`,
  MESON_TAC[HT_MODEL_SOUND;ht_entails;HT_SAT_EMPTY]);;

let HT_MODEL_WITNESS = prove
 (`!(u:ht_cosmos) m axioms es n k a r vs b p.
    ht_models u m axioms es /\ ht_pupdate axioms es (HPSubset n k a r vs b p) ==>
    !d v. m d v ==> ht_usmall u
      (ht_usubset u (d b) (ht_veval u d v [] (ht_plain_view p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pupdate] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_SUBSET_SMALL THEN
  EXISTS_TAC `ht_veval (u:ht_cosmos) d v [] (ht_plain_view w)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_models;ht_family];
    ASM_MESON_TAC[ht_models;ht_family;ht_world];
    ASM_MESON_TAC[ht_models;ht_pgood;HT_SORTED_GOOD;ht_sorted];
    REWRITE_TAC[GSYM ht_veval;GSYM ht_plain_view] THEN ASM_MESON_TAC[HT_MODEL_CLOSED]]);;
