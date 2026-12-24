(* Count positions in the original specification, not distinct terms
   or matching proofs. The header has already been removed. *)
needs "../proof/two_files.ml";;

let ht_x_positions = new_definition
 `ht_x_positions lines st =
    {i | ?pre args rest s p.
      LENGTH pre = i /\
      lines = APPEND pre (CONS (CONS 88 args) rest) /\
      ht_spec_prefix pre st = SOME s /\
      ht_full_axiom (FST(SND(SND s))) args = SOME p /\ ~ht_flt_policy p}`;;

let ht_request_positions = new_definition
 `ht_request_positions gs =
    {i | ?ls. ht_read_lines gs = SOME ls /\ i IN ht_x_positions ls ht_full_initial}`;;

let HT_ASK_COUNT = prove
 (`!line st s xs. ht_spec_step line st = SOME s /\ ht_ask line st = SOME xs ==>
    (xs = [] \/ LENGTH xs = 1) /\
    (~(xs = []) <=>
     ?args p. line = CONS 88 args /\
              ht_full_axiom (FST(SND(SND st))) args = SOME p /\ ~ht_flt_policy p)`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `line:num list` list_CASES) THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_step;ht_file_record;ht_before_record;
                ht_full_record;option_DISTINCT];
    REWRITE_TAC[ht_ask;HD;TL;CONS_11] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_BIND;option_INJ] THENL
     [STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> rhs(concl th) = `xs:term list`)) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH;NOT_CONS_NIL;ARITH] THEN
      ASM_MESON_TAC[option_INJ];
      MESON_TAC[]]]);;

let HT_X_EMPTY = prove
 (`!st. ht_x_positions [] st = {}`,
  REWRITE_TAC[ht_x_positions;EXTENSION;NOT_IN_EMPTY;IN_ELIM_THM] THEN
  MESON_TAC[APPEND_EQ_NIL;NOT_CONS_NIL]);;

let HT_X_POSITION = prove
 (`!line lines st s xs i.
    ht_spec_step line st = SOME s /\ ht_ask line st = SOME xs ==>
    (i IN ht_x_positions (CONS line lines) st <=>
     (i = 0 /\ ~(xs = [])) \/ ?j. i = SUC j /\ j IN ht_x_positions lines s)`,
  let split = prove
   (`!P:(num list)list->bool. (?l. P l) <=> P [] \/ (?h t. P (CONS h t))`,
    MESON_TAC[list_CASES]) in
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC th THEN SUBST1_TAC (CONJUNCT2 (MATCH_MP HT_ASK_COUNT th))) THEN
  REWRITE_TAC[ht_x_positions;IN_ELIM_THM] THEN GEN_REWRITE_TAC LAND_CONV [split] THEN
  ASM_REWRITE_TAC[APPEND;LENGTH;ht_spec_prefix;CONS_11;option_INJ;ht_bind] THEN
  BINOP_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM;GSYM CONJ_ASSOC] THEN
  GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM] THEN
  ASM_REWRITE_TAC[RIGHT_EXISTS_AND_THM;UNWIND_THM1;ht_bind] THEN MESON_TAC[]);;

let HT_X_POSITIONS_STEP = prove
 (`!line lines st s xs.
    ht_spec_step line st = SOME s /\ ht_ask line st = SOME xs ==>
    ht_x_positions (CONS line lines) st =
      if xs = ([]:term list) then IMAGE SUC (ht_x_positions lines s)
      else 0 INSERT IMAGE SUC (ht_x_positions lines s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[EXTENSION;IN_IMAGE;IN_INSERT] THEN ASM_MESON_TAC[HT_X_POSITION]);;

let HT_X_POSITIONS_SIZE = prove
 (`!lines st ds qs. ht_spec_fold lines st = SOME(ds,qs) ==>
                   ht_x_positions lines st HAS_SIZE LENGTH qs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_fold;ht_spec_end;HT_OPTION_GUARD;option_INJ;
                PAIR_EQ;HT_X_EMPTY] THEN MESON_TAC[HAS_SIZE_0;LENGTH];
    REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP) THEN
    SUBGOAL_THEN `IMAGE SUC (ht_x_positions t st') HAS_SIZE LENGTH (ys:term list)` ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_MESON_TAC[SUC_INJ];ALL_TAC] THEN
    SUBGOAL_THEN `ht_x_positions (CONS h t) st =
       if xs = ([]:term list) then IMAGE SUC (ht_x_positions t st')
       else 0 INSERT IMAGE SUC (ht_x_positions t st')` SUBST1_TAC THENL
     [ASM_MESON_TAC[HT_X_POSITIONS_STEP];ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD] THEN
    SUBGOAL_THEN `LENGTH (xs:term list) = 1` ASSUME_TAC THENL [ASM_MESON_TAC[HT_ASK_COUNT];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[HAS_SIZE;FINITE_INSERT;CARD_CLAUSES;IN_IMAGE;NOT_SUC;ADD1] THEN ARITH_TAC]);;

let HT_REQUEST_COUNT = prove
 (`!gs files n. ht_check_requests gs files = SOME n ==>
    ht_request_positions gs HAS_SIZE n`,
  REWRITE_TAC[ht_check_requests;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;
              FST;SND;ht_read_spec] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_request_positions;option_INJ;UNWIND_THM1;
                  SET_RULE `({i | i IN s}:num->bool) = s`] THEN
  ASM_MESON_TAC[HT_X_POSITIONS_SIZE]);;

let HT_GOAL_COUNT = prove
 (`!gs bs n. ht_check_goals gs bs = SOME n ==>
    ht_request_positions gs HAS_SIZE n`,
  REWRITE_TAC[ht_check_goals] THEN MESON_TAC[HT_REQUEST_COUNT]);;
