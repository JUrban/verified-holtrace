(* The primitive readers operate on the encoded type syntax. No
   successful primitive declaration may expose a private Ind leaf. *)
needs "../../proof/typed_user.ml";;

let HT_TD_PRIMITIVE = prove
 (`!sigty ty. (ht_type_ok sigty (typeof(Equal ty)) \/
               ht_type_ok sigty (typeof(Select ty))) ==> ht_type_ok sigty ty`,
  SUBGOAL_THEN `!k. ~(ht_stamp k = Ind)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ht_stamp;type_DISTINCT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[typeof] THEN
  DISCH_THEN(DISJ_CASES_THEN (MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES])) THEN
  REWRITE_TAC[ht_tyapp;type_INJ;type_DISTINCT] THEN ASM_MESON_TAC[]);;

let HT_TD_NODE = prove
 (`!ds tms k ty args t.
    ALL (ht_in_language ds) tms /\ ht_type_ok (ht_arity ds) ty /\ ~(k = 100) /\
    ht_typed_node tms k ty args = SOME t /\ (k = 102 ==> ht_binder_ok t) ==>
    ht_full_node tms k ty args = SOME t /\ ht_in_language ds t /\ ht_wt t /\ typeof t = ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[GSYM HT_HAS_TYPE] o GEN_REWRITE_RULE I [HT_TYPED_NODE]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_full_node;ht_in_language;ARITH] THEN
  TRY (UNDISCH_TAC `~(k = 100)` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC HT_TD_PRIMITIVE THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o CONJUNCT1 o MATCH_MP HT_INDICES) THEN
  FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [GSYM ALL_EL]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ASSUME `EL i tms = Var s u`;ht_in_language]
     (MATCH_MP (SPEC `i:num` h) (ASSUME `i < LENGTH(tms:term list)`))))) THEN
  UNDISCH_TAC `k = 102 ==> ht_binder_ok t` THEN
  ASM_REWRITE_TAC[ht_binder_ok;HT_USER_VAR]);;

let HT_TD_TERM = prove
 (`!ds tys tms k args t.
    ALL (ht_type_ok (ht_arity ds)) tys /\ ALL (ht_in_language ds) tms /\ ~(k = 100) /\
    ht_read_tmline tys tms (CONS k args) = SOME t /\ (k = 102 ==> ht_binder_ok t) ==>
    ht_full_term tys tms (CONS k args) = SOME t /\ ht_in_language ds t /\ ht_wt t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_tmline;HT_BIND;EXISTS_PAIR_THM;GSYM ALL_EL] THEN
  STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_INDEX o GEN_REWRITE_RULE I [HT_READ_INDEX]) THEN
  FIRST_ASSUM (fun h ->
    let _,args = strip_comb(lhs(concl h)) in
    if length args = 4 then
      MP_TAC(SPECL (`ds:ht_entry list`::args@[`t:term`]) HT_TD_NODE) else failwith "node") THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GSYM ALL_EL];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_full_term;ht_bind]);;

let ht_td_decl = new_definition
 `ht_td_decl k <=> k = 97 \/ k = 99 \/ k = 101 \/ k = 102`;;

let HT_TD_DECL = prove
 (`!k. ht_td_decl k ==> ht_declaration_opcode k /\ ~(k = 100) /\
     ~(k = 88) /\ ~(k = 70) /\ ~(k = 83) /\ 97 <= k`,
  REWRITE_TAC[ht_td_decl;ht_declaration_opcode] THEN ARITH_TAC);;

let HT_TD_DECL_KIND = prove
 (`!k args. ht_td_decl k ==> ht_kind (CONS k args) = if k = 97 then 1 else 2`,
  REWRITE_TAC[ht_td_decl;ht_kind;HD] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]);;

let HT_TD_DECL_ADVANCE = prove
 (`!ds tys tms db labels req k args us vs.
    ht_td_decl k /\ ALL (ht_type_ok (ht_arity ds)) tys /\ ALL (ht_in_language ds) tms /\
    ht_advance (CONS k args) (tys,tms,db,labels,ht_td_pending req) =
      SOME(us,vs,db,labels,ht_td_pending req) ==>
    ht_td_extend tys tms us vs /\
    (ht_overlay_filter k (us,vs,db,labels,ht_td_pending req) ==>
     ht_td_step (ht_task_policy job) (CONS k args) (ds,tys,tms,db,labels,req) =
        SOME(ds,us,vs,db,labels,req))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_DECL) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE (LAND_CONV) [ht_advance]) THEN
  ASM_SIMP_TAC[HT_TD_DECL_KIND] THEN ASM_CASES_TAC `k = 97` THEN
  ASM_REWRITE_TAC[ARITH;HT_BIND;option_INJ;PAIR_EQ] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_td_extend] THEN ASM_MESON_TAC[];ALL_TAC;
    REWRITE_TAC[ht_td_extend] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_overlay_filter] THEN STRIP_TAC THENL
   [UNDISCH_TAC `ht_read_tyline tys (CONS 97 args) = SOME x` THEN
    REWRITE_TAC[ht_read_tyline;ht_text;MAP;ht_ascii;CONS_11;HD;TL;NOT_CONS_NIL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[HT_BIND;option_INJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ht_type_ok (ht_arity ds) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[ht_type_ok_RULES];ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_td_step;ht_full_record;ht_kind;ht_full_type;ht_bind;NOT_CONS_NIL;HD;TL;ARITH;
      ht_type_ok_RULES];
    MP_TAC(SPECL [`ds:ht_entry list`;`tys:type list`;`tms:term list`;`k:num`;`args:num list`;
        `x:term`] HT_TD_TERM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HD];STRIP_TAC] THEN
    ASM_SIMP_TAC[ht_td_step;ht_full_record;NOT_CONS_NIL;HT_TD_DECL_KIND;ARITH;ht_bind;HD]]);;
