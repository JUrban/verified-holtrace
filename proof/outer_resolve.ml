(* The successful c wrapper supplies a fresh slot. Lookup in that
   store must find the same name at an earlier definition and prove
   the requested type is a single simultaneous instance. *)
needs "../../proof/outer_graph.ml";;

let HT_OQ_NAMED = prove
 (`!tys tms args tm.
    ht_read_qualified (word 99) tys tms args = SOME tm ==>
    ?name ty. tm = Var (ht_const name) ty /\ ~(name = "")`,
  REWRITE_TAC[HT_READ_QUALIFIED;HT_QUALIFY_TAGS;ht_const;HT_SYMBOL] THEN MESON_TAC[]);;

let HT_OQ_BAD_FRAME = prove
 (`!stack s t. ht_sm_return_frame s t ==> ht_visit_post stack s t`,
  REWRITE_TAC[ht_sm_post] THEN MESON_TAC[HT_SM_RETURN_KEEP;ht_sm_post]);;

let HT_OQ_JOIN = prove
 (`!stack s t u. ht_visit_post stack s t /\ ht_visit_post stack t u ==> ht_visit_post stack s u`,
  REWRITE_TAC[ht_visit_post;ht_claim_regs] THEN MESON_TAC[HT_OUTER_PROTECTED_TRANS]);;

let ht_oq_permits = new_definition
 `ht_oq_permits env tys tms args accept <=>
    !tm name ty. ht_read_qualified (word 99) tys tms args = SOME tm /\
       tm = Var (ht_const name) ty /\ ht_guarded_origin env name ty ==> accept tm`;;

let HT_OQ_HISTORY = prove
 (`!env tys tms args. ht_history env ==>
    ht_oq_permits env tys tms args (\tm. ht_opaque_term env tys tms (CONS 99 args) = SOME tm)`,
  REWRITE_TAC[ht_oq_permits] THEN MESON_TAC[HT_READ_DEFINED;HT_GUARDED_ORIGIN]);;

let ht_oq_resolve_spec =
 `!pc stack ra ctx env tys tms args tm z accept.
    ht_oq_permits env tys tms args accept ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+209) /\ read RSP s = stack /\ read RAX s = z /\
          read (memory :> bytes64 stack) s = ra /\
          (~(z = word 0) ==>
            ht_read_qualified (word 99) tys tms args = SOME tm /\
            ?ptr nc tb names types nodes.
             ht_od_site pc stack ra ctx ptr nc tb env (CONS tm tms) names types nodes s))
     (ht_od_accept stack ra (~(z = word 0) /\ accept tm))
     (ht_visit_post stack)`;;

let HT_OQ_RESOLVE = prove
 (ht_oq_resolve_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC(SPECL [`pc:num`;`z:int64`] HT_OQ_TEST) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc")
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_OG_SAVED)) THEN
  SUBGOAL_THEN `ht_visit_post stack s u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_visit_post;ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  ASM_CASES_TAC `z:int64 = word 0` THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OD_BAD) THENL
     [USE_THEN "pc" MP_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_SIMP_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[ht_od_accept] THEN
    MATCH_MP_TAC HT_OQ_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_SIMP_TAC[HT_OQ_BAD_FRAME];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> STRIP_ASSUME_TAC (MP h (ASSUME `~(z:int64 = word 0)`))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OQ_NAMED) THEN
  MP_TAC(SPECL (ht_od_args @ [`name:string`;`ty:type`]) HT_OD_RESOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM (fun h -> FIRST_ASSUM (fun p ->
       MP_TAC (MATCH_MP HT_OD_ADVANCE (CONJ h p)))) THEN ASM_REWRITE_TAC[];
      USE_THEN "pc" MP_TAC THEN ASM_SIMP_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_od_accept] THEN STRIP_TAC THEN ht_og_now THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];MATCH_MP_TAC HT_OQ_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN FIRST_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [ht_oq_permits]) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`ty:type`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tm = Var (ht_const name) ty`]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OQ_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_oq_site_spec =
 `!pc stack ra layout symbols nc env tys tms home body classes s.
    ht_outer_lookup_space pc stack layout symbols nc /\
    ht_place layout home body classes /\ ht_decls layout tys tms s /\
    bytes_loaded s (word pc) ht_opaquegate_mc /\
    read RBX s = FST layout /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add (FST layout) (word 368))) s = symbols /\
    ht_od_table symbols nc env tms s ==>
    ?ptr count tb names types nodes.
      ht_od_site pc stack ra (FST layout) ptr count tb env tms names types nodes s`;;

let HT_OQ_SITE = prove
 (ht_oq_site_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
     STRIP_ASSUME_TAC (MATCH_MP HT_TERM_COUNT (CONJ p d)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  MAP_EVERY EXISTS_TAC [`symbols:int64`;`nc:num`;
    vsubst [ht_t_ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 32))) s`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  MATCH_MP_TAC HT_OUTER_LOOKUP THEN EXISTS_TAC `tys:type list` THEN
  ASM_REWRITE_TAC[ht_outer_lookup_data;LET_DEF;LET_END_DEF]);;
