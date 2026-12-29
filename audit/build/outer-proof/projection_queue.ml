(* The cache may lag behind the current declaration history.
   It records a lower bound sufficient for every slot filled so far. *)
needs "../outer-proof/projection_keep.ml";;

let ht_known_clear = new_definition
 `ht_known_clear (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) writes <=>
    ALLPAIRS nonoverlapping (ht_name_regions ctx nb nc nh) writes /\
    ALLPAIRS nonoverlapping (ht_type_regions ctx tybase tc th tb tymax) writes /\
    ALLPAIRS nonoverlapping (ht_term_regions ctx base cap heads mb slots) writes`;;

let HT_KNOWN_KEEP = prove
 (`!prior old layout us vs s t writes.
    ht_known prior old layout us vs s /\ ht_protected writes s t /\ ht_known_clear layout writes
    ==> ht_known prior old layout us vs t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_known_clear] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_linked = new_definition
 `ht_linked pool layout us vs s <=>
    ?prior old. ht_known prior old layout us vs s /\ ht_projection pool prior old s`;;

let ht_link_clear = new_definition
 `ht_link_clear pool layout writes <=>
    ht_known_clear layout writes /\ ALLPAIRS nonoverlapping (ht_projection_regions pool) writes`;;

let HT_LINK_KEEP = prove
 (`!pool layout us vs s t writes.
    ht_linked pool layout us vs s /\ ht_protected writes s t /\ ht_link_clear pool layout writes
    ==> ht_linked pool layout us vs t`,
  REWRITE_TAC[ht_linked;ht_link_clear] THEN MESON_TAC[HT_KNOWN_KEEP;HT_PROJECTION_KEEP]);;

let ht_link_aux = new_definition
 `ht_link_aux pool layout aux q ps s <=>
    aux q ps s /\ ht_linked pool layout (FST(SND(SND q))) (FST(SND(SND(SND q)))) s`;;

let ht_link_place = new_definition
 `ht_link_place pool layout stack <=>
    ALLPAIRS nonoverlapping (ht_projection_regions pool)
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_link_clear pool layout [(word_sub (word_sub stack (word 24)) (word 16),16)] /\
    ht_link_clear pool layout [(word_sub stack (word 32),32)] /\
    ht_link_clear pool layout (ht_qwrites (word_sub stack (word 24)) (FST layout))`;;

let HT_FIXED_DECLS = prove
 (`!k xs st st'. ht_fixed_opcode k /\ ht_advance (CONS k xs) st = SOME st'
      ==> FST st' = FST st /\ FST(SND st') = FST(SND st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_fixed_opcode;EXISTS_BOOL_THM;ht_fixed_tag] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[ht_advance;ht_kind;HD;ARITH_EQ;FST;SND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[HT_BIND;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  MESON_TAC[]);;

let ht_link_advances_spec =
 `!pool layout pc stack cells ends room limit code ps.
    ht_proof_place layout pc stack cells ends room limit code /\ ht_link_place pool layout stack
    ==> ht_advances layout (word_sub stack (word 24))
         (\q. ht_link_aux pool layout (ht_proof_aux (FST layout) pc cells ends room limit code) q ps)`;;

let ht_link_pending_spec =
 `!pool layout pc stack cells ends room limit code.
    ht_proof_place layout pc stack cells ends room limit code /\ ht_link_place pool layout stack
    ==> ht_aux_pending layout stack
         (ht_link_aux pool layout (ht_proof_aux (FST layout) pc cells ends room limit code))`;;

let HT_LINK_ADVANCES = prove
 (ht_link_advances_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_advances;ht_link_aux;FST;SND;ht_proof_place;
    ht_link_place;ht_linked] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_wrapper_frame] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_PROOF_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))`;
                          `s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_PROOF_ADVANCE;HT_POLICY_DECL];
    MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_PROJECTION_KEEP]]);;

let HT_LINK_PENDING = prove
 (ht_link_pending_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_aux_pending;ht_other_stable] o
               MATCH_MP HT_PROOF_PENDING) THEN
  REWRITE_TAC[ht_aux_pending;ht_other_stable] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HT_LINK_ADVANCES THEN ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_link_aux;FST;SND] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_link_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_link_place`)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[HT_LINK_KEEP;HT_DRIVE_PROTECTED]];
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[HT_LINK_KEEP;HT_INIT_PROTECTED]];
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_queue_effect;GSYM ht_qwrites]) THEN
    ASM_MESON_TAC[HT_LINK_KEEP;HT_FIXED_DECLS;ht_fixed_opcode]]);;
