(* The model construction proceeds oldest entry first. Each prefix
   needs the permitted axioms only at statements expressible there. *)
needs "../proof/interpret_entry.ml";;

let ht_realizes = new_definition
 `ht_realizes (u:ht_cosmos) i es ops c <=>
    ht_sort_values u c /\ ops 0 [] = i /\
    !ops' c' rho d v. ht_keeps es ops c ops' c' /\ ht_assigns u ops' c' rho d v ==>
      !e. MEM e es ==> ht_uentry u d v e`;;

let HT_REALIZES_EMPTY = prove
 (`!(u:ht_cosmos) i. ht_universe_ok u ==>
    ht_realizes u i [] (\k xs. i) (\n. ht_pick u)`,
  REWRITE_TAC[ht_realizes;ht_sort_values;MEM] THEN SIMP_TAC[HT_PICK]);;

let HT_KEEPS_IND = prove
 (`!es (ops:num->(A ht_sort)list->A->bool) c ops' c'.
     ht_keeps es ops c ops' c' ==> ops 0 [] = ops' 0 []`,
  SUBGOAL_THEN `!es. MEM 0 (MAP (\d. FST (SND d)) (ht_pops es))` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_pops;MAP;MAP_APPEND;MEM_APPEND;MEM;FST;SND];
    REWRITE_TAC[ht_keeps] THEN ASM_MESON_TAC[]]);;

let HT_REALIZES_STEP = prove
 (`!(u:ht_cosmos) i es ops c e ops' c'.
     ht_realizes u i es ops c /\ ht_sort_values u c' /\
     ht_keeps es ops c ops' c' /\ ht_installs u es ops' c' e
     ==> ht_realizes u i (CONS e es) ops' c'`,
  REWRITE_TAC[ht_realizes;ht_installs;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[HT_KEEPS_IND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_MESON_TAC[];
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_KEEPS_TAIL) THEN
    ASM_MESON_TAC[HT_KEEPS_TRANS]]);;

let HT_REALIZES_ENTRIES = prove
 (`!(u:ht_cosmos) i es ops c d v.
    ht_realizes u i es ops c /\ ht_valuations u ops c d v ==>
    !e. MEM e es ==> ht_uentry u d v e`,
  REWRITE_TAC[ht_realizes;ht_valuations] THEN MESON_TAC[HT_KEEPS_REFL]);;

let HT_REALIZES_UPDATE = prove
 (`!(u:ht_cosmos) i es ops c axioms e.
    ht_universe_ok u /\ ht_realizes u i es ops c /\
    ht_models u (ht_valuations u ops c) axioms es /\ ht_pupdate axioms es e ==>
    ?ops' c'. ht_keeps es ops c ops' c' /\ ht_realizes u i (CONS e es) ops' c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;`axioms:ht_plain_tm->bool`;
      `es:ht_plain_entry list`;`e:ht_plain_entry`] HT_INSTALL_UPDATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_realizes];
    ASM_MESON_TAC[HT_REALIZES_STEP]]);;

let ht_axioms_hold = new_definition
 `ht_axioms_hold (u:ht_cosmos) i axioms es <=>
    !ops c d v t. ht_realizes u i es ops c /\ ht_valuations u ops c d v /\
      axioms t /\ ht_pgood es t HBoolT ==>
      ht_veval u d v [] (ht_plain_view t) = ht_bit u T`;;

let HT_REALIZES_MODEL = prove
 (`!(u:ht_cosmos) i axioms es ops c.
    ht_universe_ok u /\ ht_realizes u i es ops c /\ ht_axioms_hold u i axioms es
    ==> ht_models u (ht_valuations u ops c) axioms es`,
  REWRITE_TAC[ht_models;ht_axioms_hold] THEN
  MESON_TAC[HT_REALIZES_ENTRIES;HT_VALUATIONS_FAMILY]);;

let HT_REALIZES_THEORY = prove
 (`!(u:ht_cosmos) i axioms es.
    ht_universe_ok u /\ ht_ptheory axioms es /\
    (!more ds. es = APPEND more ds ==> ht_axioms_hold u i axioms ds)
    ==> ?ops c. ht_realizes u i es ops c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [MESON_TAC[HT_REALIZES_EMPTY];ALL_TAC] THEN
  REWRITE_TAC[ht_ptheory] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!more ds. t = APPEND more ds ==>
       ht_axioms_hold (u:ht_cosmos) i axioms ds` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`CONS (h:ht_plain_entry) more`;`ds:ht_plain_entry list`]) THEN
    ASM_REWRITE_TAC[APPEND];ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> if is_imp (concl th) then MP_TAC th else failwith "ih") THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `ops:num->(A ht_sort)list->A->bool`
    (X_CHOOSE_THEN `c:string->A ht_sort->A` ASSUME_TAC)) THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`i:A->bool`;`t:ht_plain_entry list`;
   `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`;`axioms:ht_plain_tm->bool`;
   `h:ht_plain_entry`] HT_REALIZES_UPDATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HT_REALIZES_MODEL THEN EXISTS_TAC `i:A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`[]:ht_plain_entry list`;`t:ht_plain_entry list`]) THEN
    REWRITE_TAC[APPEND];
    MESON_TAC[]]);;

let HT_INHABITED_MODEL = prove
 (`!(u:ht_cosmos) i axioms es.
    ht_universe_ok u /\ ht_ptheory axioms es /\
    (!more ds. es = APPEND more ds ==> ht_axioms_hold u i axioms ds) ==>
    ?ops c. ht_realizes u i es ops c /\ ht_models u (ht_valuations u ops c) axioms es /\
            (?d v. ht_valuations u ops c d v)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    MP_TAC (MATCH_MP HT_REALIZES_THEORY th) THEN STRIP_ASSUME_TAC th) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_REALIZES_MODEL THEN EXISTS_TAC `i:A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`[]:ht_plain_entry list`;`es:ht_plain_entry list`]) THEN
    REWRITE_TAC[APPEND];
    MATCH_MP_TAC HT_VALUATIONS_INHABITED THEN ASM_MESON_TAC[ht_realizes]]);;

let HT_AXIOM_FREE_MODEL = prove
 (`!(u:ht_cosmos) i es. ht_universe_ok u /\ ht_ptheory {} es ==>
    ?ops c. ht_realizes u i es ops c /\ ht_models u (ht_valuations u ops c) {} es /\
            (?d v. ht_valuations u ops c d v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_INHABITED_MODEL THEN
  ASM_REWRITE_TAC[ht_axioms_hold;REWRITE_RULE[IN] NOT_IN_EMPTY]);;
