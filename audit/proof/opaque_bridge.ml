(* The ordinary handler sees the same term and theorem slots as the
   extended reader. It needs no assumption that a theorem in the
   archive has a derivation without the current definitions. *)
needs "../../proof/policy.ml";;
needs "../../proof/opaque_stream.ml";;

let ht_attach = new_definition
 `ht_attach env fresh (tys,tms,db,names,pending) = (env,fresh,tys,tms,db,names,pending)`;;

let HT_ATTACH_LIVE = prove
 (`!env fresh st. ht_opaque_live (ht_attach env fresh st) ==> ht_term_live st`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_opaque_live;ht_attach;ht_term_live] THEN MESON_TAC[]);;

let HT_IMPORT_NODE = prove
 (`!env tms tag ty rest t.
    ~(tag = 100) /\ ht_typed_node tms tag ty rest = SOME t
    ==> ht_opaque_node env tms tag ty rest = SOME t /\
        ht_wt t /\ typeof t = ty /\ (~(tag = 102) ==> ht_binder_ok t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_opaque_node;ht_try] THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[HT_TYPED_NODE;GSYM HT_HAS_TYPE] o
    check (fun h -> is_eq (concl h))) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_binder_ok] THEN ASM_MESON_TAC[]);;

let HT_IMPORT_TERM = prove
 (`!env tys tms tag rest t.
    ~(tag = 100) /\ ht_read_tmline tys tms (CONS tag rest) = SOME t /\
    (tag = 102 ==> ht_binder_ok t)
    ==> ht_opaque_term env tys tms (CONS tag rest) = SOME t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_tmline;ht_opaque_term;HT_BIND] THEN
  STRIP_TAC THEN EXISTS_TAC `x:num#num list` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `t:term` THEN
  ASM_REWRITE_TAC[HT_OPTION_GUARD;option_INJ] THEN
  ASM_MESON_TAC[HT_IMPORT_NODE]);;

let HT_IMPORT_RULE = prove
 (`!tys tms n tag rest r.
    ht_read_inference tys tms n (CONS tag rest) = SOME r /\
    (tag = 70 \/ tag = 83 ==> ht_named_permitted r) ==> ht_named_permitted r`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference;CONS_11] THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN TRY (ASM_REWRITE_TAC[ht_named_permitted] THEN NO_TAC) THEN ASM_MESON_TAC[]);;

let ht_overlay_filter = new_definition
 `ht_overlay_filter tag (tys:type list,tms,db:(term list#term)list,names:(num list)list,pending) <=>
     (tag = 102 ==> ht_binder_ok (HD tms)) /\
     (tag = 70 \/ tag = 83 ==> !r. pending = SOME r ==> ht_named_permitted r)`;;

let ht_overlay_flag = new_definition
 `ht_overlay_flag line fresh <=>
    fresh /\ ~(ht_kind line = 0) /\ ~(ht_kind line = 3)`;;

let ht_import_step_spec =
 `!env fresh tag rest st st'.
    ~(tag = 100) /\ ~(tag = 67) /\ (tag = 116 ==> ~fresh) /\
    ht_set_advance (CONS tag rest) st = SOME st' /\ ht_overlay_filter tag st' ==>
    ht_opaque_advance (CONS tag rest) (ht_attach env fresh st) =
      SOME(ht_attach env (ht_overlay_flag (CONS tag rest) fresh) st')`;;

let HT_IMPORT_STEP = prove
 (ht_import_step_spec,
  REPLICATE_TAC 4 GEN_TAC THEN REPLICATE_TAC 4
   (GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN GEN_TAC) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_SET_ADVANCE;ht_opaque_advance;ht_attach;NOT_CONS_NIL;HD] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h ->
    is_eq(concl h) && is_var (rhs(concl h)) && fst(dest_var(rhs(concl h))) = "st'")) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_overlay_filter;HD;option_INJ]) THEN
  ASM_REWRITE_TAC[ht_attach;ht_overlay_flag;ARITH_EQ] THEN
  REWRITE_TAC[option_INJ;UNWIND_THM2;UNWIND_THM1;PAIR_EQ;CONS_11] THENL
   [EXISTS_TAC `x:term` THEN REWRITE_TAC[] THEN MATCH_MP_TAC HT_IMPORT_TERM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `~fresh` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_kind (CONS tag rest) = 3` THEN REWRITE_TAC[ht_kind;HD] THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[ht_opaque_claim;ht_bind;option_INJ]];
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INFERENCE_KIND o REWRITE_RULE[HT_READ_INFERENCE]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_IMPORT_RULE THEN
    MAP_EVERY EXISTS_TAC [`p1:type list`;`p1':term list`;`LENGTH(p1'':(term list#term)list)`;
     `tag:num`;`rest:num list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
