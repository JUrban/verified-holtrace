(* The body comes from the unique slot decoded from this C record.
   This term is used only to name a postcondition before execution. *)
needs "../../proof/flex_match.ml";;
needs "../../proof/flex_plan.ml";;

let ht_fz_rhs = new_definition
 `ht_fz_rhs name tms bs = @rhs. ?i.
    ht_decode_slot (LENGTH tms) (MAP val (bs:byte list)) = SOME(i,ht_text name) /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs)`;;

let HT_FZ_RHS = prove
 (`!name tms bs i rhs.
    ht_decode_slot (LENGTH tms) (MAP val (bs:byte list)) = SOME(i,ht_text name) /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) ==>
    ht_fz_rhs name tms bs = rhs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fz_rhs] THEN STRIP_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `other:term` THEN
  ASM_REWRITE_TAC[option_INJ;PAIR_EQ] THEN REWRITE_TAC[ht_slot;equation] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_slot;equation]) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `i:num = j`]) THEN ASM_MESON_TAC[term_INJ];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]]);;

let HT_FZ_FORMAT = prove
 (`!name (body:term option) (ws:int16 list).
    MAP val ws = FST(SND(ht_fp_format body name))
    ==> ws = [] \/ ?goal. MAP val ws = ht_expected_term goal`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `body:term option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_fp_format;ht_declaration_pin;MAP_EQ_NIL] THEN MESON_TAC[]);;

let HT_FZ_INTRO_CASE = prove
 (`!env name body ws tm.
    ht_fp_side (name,body) /\ MAP val ws = FST(SND(ht_fp_format body name)) /\
    ht_fz_valid T env name ws tm ==>
    ?rhs. tm = (Var (ht_user name) (typeof rhs) === rhs) /\
          ht_fp_closed rhs /\ (body = NONE \/ body = SOME rhs)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `body:term option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r:term` SUBST1_TAC)) THEN
  REWRITE_TAC[ht_fp_format;ht_declaration_pin;ht_fp_side;ht_fz_valid;ht_fx_valid;
    option_INJ;option_DISTINCT;ht_fp_closed] THENL
   [SUBGOAL_THEN `!t. ~(ht_expected_term t = [])` ASSUME_TAC THENL
     [MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_expected_term;NOT_CONS_NIL];ALL_TAC] THEN
    ASM_MESON_TAC[];
    STRIP_TAC THENL
     [EXISTS_TAC `r:term` THEN ASM_MESON_TAC[HT_EXPECT_INJ];
      UNDISCH_TAC `MAP val (ws:int16 list) =
         ht_expected_term (Var (ht_user name) (typeof r) === r)` THEN
      ASM_REWRITE_TAC[MAP;equation;ht_expected_term;NOT_CONS_NIL]]]);;

let HT_FZ_BODY = prove
 (`!env tms name body ws bs i tm rhs.
    ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\ ht_fresh env name /\
    ht_fp_side (name,body) /\ MAP val ws = FST(SND(ht_fp_format body name)) /\
    ht_fz_valid T env name ws tm /\ ht_slot tms i tm /\
    ht_decode_slot (LENGTH tms) (MAP val (bs:byte list)) = SOME(i,ht_text name) /\
    rhs = ht_fz_rhs name tms bs ==>
    ht_intro env name rhs /\ ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\
    (body = NONE \/ body = SOME rhs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:(string#term)list`;`name:string`;`body:term option`;`ws:int16 list`;
    `tm:term`] HT_FZ_INTRO_CASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:term` (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tm = (Var (ht_user name) (typeof r) === r)`]) THEN
  MP_TAC(SPECL [`name:string`;`tms:term list`;`bs:byte list`;`i:num`;`r:term`] HT_FZ_RHS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL [`env:(string#term)list`;`tms:term list`;`LENGTH(tms:term list)-1-i`;
    `Var (ht_user name) (typeof r)`;`r:term`] HT_SCOPE_EQUATION) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_fp_closed;HT_SEALED_RHS]) THEN
  ASM_REWRITE_TAC[ht_intro]);;
