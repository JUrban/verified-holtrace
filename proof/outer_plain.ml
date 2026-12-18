(* Factor out the extension fields to reuse the ordinary store and
   queue frame lemmas when updating the tag or pending-definition bit. *)
needs "../../proof/outer_common.ml";;

let ht_outer_plain = new_definition
 `ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y =
    ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids (ht_drive_saved stack ra b x y))`;;

let HT_OUTER_SPLIT = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag u xs st s.
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms tag u xs st s <=>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st s /\
    ht_outer_extra pc (FST layout) root pins ptr ws axs symbols nc env rest fresh tms tag s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_outer_run;ht_outer_keep;ht_ev_save;ht_ev_extra;
    ht_outer_plain;ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;ht_ready;ht_exports_of] THEN MESON_TAC[]);;

let ht_outer_isolated = new_definition
 `ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes <=>
    let ctx = FST layout in
    ALL (nonoverlapping (word_sub stack (word 24),32)) writes /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 152),32)) writes /\
    ht_ev_clear pc ctx lb lc lh ids writes /\
    ht_link_clear pool layout writes /\
    ht_i_clear ctx pc base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail) writes`;;

let ht_outer_protect_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y writes u xs st s t.
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_protected writes s t /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st s ==>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st t`;;

let HT_OUTER_PROTECT = prove
 (ht_outer_protect_spec,
  MAP_EVERY X_GEN_TAC ((tl(tl ht_outer_prefix_args)) @ [`writes:(int64#num)list`;`u:int64`;`xs:byte list`]) THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_outer_isolated;ht_outer_plain;ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;ht_ready;ht_exports_of;
    ht_queue_aux;ht_link_aux] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_outer_st @ [`s:x86state`;`t:x86state`]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN let w = `writes:(int64#num)list` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [w;s;`t:x86state`;mk_icomb(mk_icomb(`word_add:int64->int64->int64`,ht_t_ctx),
      `word 144:int64`);`8`] HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0;ARITH];
    MATCH_MP_TAC HT_PASS_DECLS THEN MAP_EVERY EXISTS_TAC [w;s] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_link_clear]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_EV_RETAIN THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded];
    EXISTS_TAC `ps:(num#num)list` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_STASH_MEMORY THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_I_AUX_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[]]]);;

let HT_OUTER_MEMORY = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st s t.
    read memory t = read memory s /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st s ==>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_OUTER_PROTECT THEN
  MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_outer_isolated;ht_protected;READ_COMPONENT_COMPOSE;LET_DEF;LET_END_DEF;
    ht_i_clear;ht_i_hold_clear;ht_proof_clear;ht_proof_regions;ht_ev_clear;ht_link_clear;
    ALL;ALLPAIRS] THEN
  SPEC_TAC(mk_var("layout",type_of ht_layout_tm),mk_var("layout",type_of ht_layout_tm)) THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear;GSYM ALLPAIRS_MEM;MEM]);;

let HT_OUTER_STASH = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs tys tms db ns pending s.
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs (tys,tms,db,ns,pending) s ==>
    ht_decls layout tys tms s /\ ht_drive_saved stack ra b x y s /\
    (?ps. ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
          ht_i_pairs (FST layout) base cap pending ps s)`,
  REWRITE_TAC[ht_outer_plain;ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;ht_ready;ht_exports_of;
    ht_ev_save;ht_queue_aux;ht_link_aux;ht_i_aux;ht_i_hold] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ps:(num#num)list` THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_DATA = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal ==>
    ht_place layout pc (word_sub stack (word 24)) classes /\ cap < 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_common;ht_sg_layout;ht_ev_layout;ht_ev_place;
    ht_suite_layout;ht_sq_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `cap <= 2 EXP 61` THEN ARITH_TAC);;

let HT_OUTER_READY = prove
 (`!layout pc stack classes tys tms s.
    ht_place layout pc stack classes /\ ht_decls layout tys tms s ==>
    ht_og_ready (FST layout) tms s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_TERM_COUNT h) THEN
    MP_TAC(MATCH_MP HT_SG_STORES (CONJUNCT2 h)) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_place] (CONJUNCT1 h)))) THEN
  STRIP_TAC THEN FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
    STRIP_ASSUME_TAC (MATCH_MP HT_SG_TABLES (CONJ p d)))) THEN
  MATCH_MP_TAC HT_OG_READY THEN MAP_EVERY EXISTS_TAC
    [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`types:num->type->bool`;
     `nodes:num->term->bool`;`slots:int64`;`raw:int64 list`] THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_WORD = prove
 (`!a writes s t. ht_protected writes s t /\ ALL (nonoverlapping (a,8)) writes ==>
    read (memory :> bytes64 a) t = read (memory :> bytes64 a) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `0` o REWRITE_RULE[ht_same_words] o
    MATCH_MP HT_PROTECTED_WORDS) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;
