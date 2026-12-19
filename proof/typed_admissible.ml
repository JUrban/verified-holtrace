(* The name guard runs when an inference is queued, while the
   corresponding claim can arrive many records later. Keep that evidence
   in the logical invariant without allocating another machine field. *)
needs "../../proof/typed_transition.ml";;

let ht_td_admissible = new_definition
 `ht_td_admissible (ds,tys:type list,tms:term list,db:(term list#term)list,
                     labels:(num list)list,req) <=>
    !r. req = HOrdinary r ==> ht_admissible ds r`;;

let HT_TD_ADMISSIBLE_START = prove
 (`ht_td_admissible ht_full_initial`,
  REWRITE_TAC[ht_td_admissible;ht_full_initial;distinctness "ht_request"]);;

let HT_TD_ADMISSIBLE_RECORD = prove
 (`!policy line st st'. ht_td_admissible st /\ ht_full_record policy line st = SOME st' ==>
    ht_td_admissible st'`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;
    option_DISTINCT;PAIR_EQ;ht_td_admissible] THEN
  MESON_TAC[distinctness "ht_request";injectivity "ht_request"]);;

let HT_TD_ADMISSIBLE_STEP = prove
 (`!policy line st st'. ht_td_admissible st /\ ht_td_step policy line st = SOME st'
    ==> ht_td_admissible st'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_step;HT_BIND] THEN
  ASM_CASES_TAC `HD (line:num list) = 88` THEN ASM_REWRITE_TAC[option_INJ] THEN
  MESON_TAC[HT_TD_ADMISSIBLE_RECORD]);;

let ht_td_checked = new_definition
 `ht_td_checked extra st (s:x86state) <=> ht_td_admissible st /\ extra st s`;;

let HT_TD_CHECKED_STATE = prove
 (`!pc stack ctx run extra a bs st s.
    ht_td_state job pc stack ctx run (ht_td_checked extra) a bs st s <=>
    ht_td_admissible st /\ ht_td_state job pc stack ctx run extra a bs st s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_state;ht_td_guard;ht_td_fields;ht_td_checked] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ht_protected [(word_sub stack (word 40),40)] s s` MP_TAC THENL
   [REWRITE_TAC[ht_protected];MESON_TAC[]]);;

let HT_TD_CHECKED_START = prove
 (`!stack extra s. ht_td_guard stack (ht_td_checked extra ht_full_initial) s <=>
    ht_td_guard stack (extra ht_full_initial) s`,
  REWRITE_TAC[ht_td_guard;ht_td_checked;HT_TD_ADMISSIBLE_START]);;

let ht_td_safe_handlers = new_definition
 `ht_td_safe_handlers job pc stack ctx state_ok keep <=>
    !st bs a c xs more watch s.
      ht_td_admissible st /\ ht_full_live (ht_task_policy job) st /\ ht_drive_region a bs pc stack /\
      ht_take_record bs = SOME(c,xs,more) /\
      ht_td_landing pc stack ctx a c xs more watch s /\ state_ok a bs st s ==>
      eventually x86 (ht_td_after job pc stack ctx state_ok keep a c xs more st) s`;;

let HT_TD_CHECKED_AFTER = prove
 (`!pc stack ctx run extra keep a c xs more st s.
    ht_td_admissible st /\
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx
      (ht_td_state job pc stack ctx run extra) keep a c xs more st) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx
      (ht_td_state job pc stack ctx run (ht_td_checked extra)) keep a c xs more st) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC (`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  GEN_TAC THEN REWRITE_TAC[ht_td_after;HT_TD_CHECKED_STATE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`tail:byte list`;mk_var("st'",type_of ht_td_st)] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ACCEPT_TAC(MATCH_MP HT_TD_ADMISSIBLE_STEP (CONJ h k)))));;

let HT_TD_CHECKED_HANDLERS = prove
 (`!pc stack ctx run extra keep.
    ht_td_safe_handlers job pc (word_sub stack (word 24)) ctx (ht_td_state job pc stack ctx run extra) keep ==>
    ht_td_handlers job pc (word_sub stack (word 24)) ctx (ht_td_state job pc stack ctx run (ht_td_checked extra)) keep`,
  REWRITE_TAC[ht_td_safe_handlers;ht_td_handlers;HT_TD_CHECKED_STATE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TD_CHECKED_AFTER THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPECL
    [mk_var("st",type_of ht_td_st);`bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;
     `more:byte list`;`watch:bool`;`s:x86state`]) THEN ASM_REWRITE_TAC[]);;

let HT_TD_SAFE_GATE =
  let args = fst(strip_forall(concl HT_TD_GATE)) in
  let gate = SPECL (butlast args @ [mk_comb(`ht_td_checked`,last args)]) HT_TD_GATE in
  prove(subst [`ht_td_safe_handlers`,`ht_td_handlers`] (concl HT_TD_GATE),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[HT_TD_CHECKED_START] gate) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TD_CHECKED_HANDLERS THEN ASM_REWRITE_TAC[]);;

let HT_TD_SAFE_CONDITIONAL = ht_td_instance_proof
  (subst [`ht_td_safe_handlers`,`ht_td_handlers`] ht_td_conditional_spec)
  `ht_td_safe_handlers` HT_TD_SAFE_GATE;;
