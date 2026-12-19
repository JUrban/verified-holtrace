(* Lift an ordinary queue transition to the extended language.
   Type instantiation takes replacements from the live type slots. *)
needs "../../proof/typed_admissible.ml";;
needs "../../proof/typed_defclaim.ml";;
needs "../../proof/typed_decl.ml";;

let HT_TD_RULE_TYPES = prove
 (`!ds tys tms n line r.
    ALL (ht_type_ok (ht_arity ds)) tys /\ ht_read_inference tys tms n line = SOME r ==>
    ht_legal_types ds r`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference;ht_legal_types] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[distinctness "ht_rule";injectivity "ht_rule"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    MP_TAC (MATCH_MP HT_SELECTED_PAIRS (CONJ h k)))) THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL_MAP;o_DEF] THEN SIMP_TAC[]);;

let HT_TD_RULE_ALLOWED = prove
 (`!ds tys tms n tag args r.
    ALL (ht_type_ok (ht_arity ds)) tys /\ ALL (ht_in_language ds) tms /\
    ht_read_inference tys tms n (CONS tag args) = SOME r /\
    (tag = 70 \/ tag = 83 ==> ht_named_permitted r) ==> ht_admissible ds r`,
  REWRITE_TAC[ht_admissible] THEN MESON_TAC[HT_IMPORT_RULE;HT_SELECTED_RULE;HT_TD_RULE_TYPES]);;

let HT_TD_RULE_TAG = prove
 (`!tys tms n k args r.
    ht_read_inference tys tms n (CONS k args) = SOME r ==> k < 97 /\ ~(k = 47)`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference;CONS_11] THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC);;

let ht_td_ordinary = new_definition
 `ht_td_ordinary k req <=>
    ~ht_declaration_opcode k /\ ~(k = 65) /\ ~(k = 68) /\ ~(k = 67) /\ ~(k = 88) /\
    (k = 116 ==> ~ht_td_law req /\ ~ht_td_definition req)`;;

let ht_td_request_after = new_definition
 `ht_td_request_after k fresh req req' <=>
    (k = 47 /\ req' = req) \/
    (ht_td_flag k fresh = word 0 /\ (req' = HIdle \/ ?r. req' = HOrdinary r))`;;

let HT_TD_KIND = prove
 (`!k args req. ht_td_ordinary k req ==>
    ht_kind (CONS k args) = if k = 116 then 3 else if k = 47 then 4 else 0`,
  REWRITE_TAC[ht_td_ordinary;ht_declaration_opcode;ht_kind;HD;DE_MORGAN_THM] THEN SIMP_TAC[]);;

let ht_td_ordinary_spec =
 `!k args fresh ds tys tms db labels req post.
    ht_td_ordinary k req /\ ht_td_forward k fresh /\
    (k = 116 ==> fresh = word 0) /\
    (val fresh <= 1 /\ ht_td_pending req = NONE ==> ht_full_replaceable req) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\ ht_td_admissible (ds,tys,tms,db,labels,req) /\
    ht_set_advance (CONS k args) (tys,tms,db,labels,ht_td_pending req) = SOME post /\
    ht_overlay_filter k post ==>
    ?db' labels' req'.
      post = (tys,tms,db',labels',ht_td_pending req') /\
      ht_td_step (ht_task_policy job) (CONS k args) (ds,tys,tms,db,labels,req) =
        SOME(ds,tys,tms,db',labels',req') /\
      ht_td_request_after k fresh req req'`;;

let HT_TD_ORDINARY = prove
 (ht_td_ordinary_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    ASSUME_TAC(MATCH_MP (SPECL [`k:num`;`args:num list`;`req:ht_request`] HT_TD_KIND)
      (CONJUNCT1 h)) THEN MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_ordinary]) THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [HT_SET_ADVANCE]) THEN
  ASM_CASES_TAC `k = 116` THENL
   [ASM_REWRITE_TAC[ARITH;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ] THEN
    DISCH_THEN (X_CHOOSE_THEN `r:ht_rule` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:term list` (X_CHOOSE_THEN `p:term` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `req = HOrdinary r` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_td_pending req = SOME r` THEN
      STRUCT_CASES_TAC (SPEC `req:ht_request` (cases "ht_request")) THEN
      REWRITE_TAC[ht_td_pending;option_INJ;option_DISTINCT] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `ht_admissible ds r` ASSUME_TAC THENL
     [FIRST_ASSUM (MP_TAC o SPEC `r:ht_rule` o GEN_REWRITE_RULE I [ht_td_admissible]) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
      ASSUME_TAC(MATCH_MP HT_SELECTED_CLAIM (CONJ h k)))) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h,p) (db:(term list#term)list)`;`labels:(num list)list`;`HIdle`] THEN
    ASM_SIMP_TAC[ht_td_step;ht_full_record;ht_kind;NOT_CONS_NIL;HD;ARITH;ht_bind;FST;SND;
      ht_td_pending;ht_full_claim;ht_td_request_after;ht_td_flag];ALL_TAC] THEN
  ASM_CASES_TAC `k = 47` THENL
   [ASM_REWRITE_TAC[ARITH;HT_BIND;option_INJ] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`CONS (x:num list) labels`;`req:ht_request`] THEN
    ASM_REWRITE_TAC[ht_td_step;ht_full_record;ht_kind;NOT_CONS_NIL;HD;ARITH;ht_bind;
      ht_td_request_after];ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH;HT_OPTION_GUARD;HT_BIND;option_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:ht_rule` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h -> is_eq(concl h) &&
    rhs(concl h) = mk_var("post",type_of ht_td_post))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_RULE_TAG) THEN
  SUBGOAL_THEN `ht_full_replaceable req` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_td_forward]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_admissible ds r` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TD_RULE_ALLOWED THEN MAP_EVERY EXISTS_TAC
     [`tys:type list`;`tms:term list`;`LENGTH(db:(term list#term)list)`;`k:num`;`args:num list`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_overlay_filter]) THEN
    REWRITE_TAC[option_INJ] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`labels:(num list)list`;`HOrdinary r`] THEN
  ASM_REWRITE_TAC[ht_td_step;ht_full_record;NOT_CONS_NIL;HD;ARITH;ht_bind;ht_td_pending;
    ht_td_request_after;ht_td_flag;GSYM NOT_LT] THEN MESON_TAC[]);;
