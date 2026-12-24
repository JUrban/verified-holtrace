(* Retain the projection cache and pending substitutions together. *)
needs "../../proof/inst_hold.ml";;
needs "../../proof/projection_boot.ml";;

let ht_i_link_advances_spec =
 `!pool layout pc stack base cap cells ends room limit code ps.
    ht_i_place layout pc stack base cap cells ends room limit code /\ ht_link_place pool layout stack
    ==> ht_advances layout (word_sub stack (word 24))
         (\q. ht_link_aux pool layout (ht_i_aux (FST layout) pc base cap cells ends room limit code) q ps)`;;

let ht_i_link_pending_spec =
 `!pool layout pc stack base cap cells ends room limit code.
    ht_i_place layout pc stack base cap cells ends room limit code /\ ht_link_place pool layout stack
    ==> ht_aux_pending layout stack
         (ht_link_aux pool layout (ht_i_aux (FST layout) pc base cap cells ends room limit code))`;;

let HT_I_LINK_ADVANCES = prove
 (ht_i_link_advances_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_advances;ht_link_aux;FST;SND;ht_i_place;
    ht_link_place;ht_linked] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_wrapper_frame] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_I_AUX_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))`;
                          `s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_I_AUX_ADVANCE;HT_I_DECL];
    MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_PROJECTION_KEEP]]);;

let HT_I_LINK_PENDING = prove
 (ht_i_link_pending_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_aux_pending;ht_other_stable] o
               MATCH_MP HT_I_PENDING) THEN
  REWRITE_TAC[ht_aux_pending;ht_other_stable] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HT_I_LINK_ADVANCES THEN ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC] THEN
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

let ht_i_areas = new_definition
 `ht_i_areas (ctx:int64) (base:int64) cap areas =
     CONS (word_add ctx (word 288),24) (CONS (base,8*cap) areas)`;;

let ht_i_state = new_definition
 `ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep =
     ht_ready pc stack layout classes
       (ht_queue_aux layout pc (ht_i_areas (FST layout) base cap areas) (ht_link_aux pool layout
         (ht_i_aux (FST layout) pc base cap cells ends room limit code))) keep`;;

let ht_i_blank = new_definition
 `ht_i_blank ctx pc base cap cells ends room limit code s <=>
    bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    read (memory :> bytes64 (word_add ctx (word 288))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 296))) s = word cap /\
    ht_claims_blank ctx (pc+568) cells ends room limit code s`;;

let HT_I_INITIAL = prove
 (`!ctx pc base cap cells ends room limit code s.
    ht_i_blank ctx pc base cap cells ends room limit code s ==>
    !q body. ht_i_aux ctx pc base cap cells ends room limit code (q,body,ht_initial) [] s`,
  REWRITE_TAC[ht_i_aux;ht_i_blank] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[HT_PROOF_INITIAL] THEN
  ASM_REWRITE_TAC[ht_i_hold;ht_i_pairs;ht_initial;ht_i_pending;option_DISTINCT]);;

let ht_i_link_prefix_spec =
 `!pool areas bs a pc stack ra b x y layout classes base cap cells ends room limit code.
    ht_queue_boot a bs layout pc stack classes (ht_i_areas (FST layout) base cap areas) /\
    ht_i_place layout pc stack base cap cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_claim_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_i_state pool pc (word_sub stack (word 24)) layout classes areas base cap cells ends room limit code (ht_drive_saved stack ra b x y))
      (ht_drive_saved stack ra b x y) ht_beta_sequent
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_i_blank (FST layout) pc base cap cells ends room limit code s /\ ht_projection_blank pool s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_I_LINK_PREFIX = prove
 (ht_i_link_prefix_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "boot")
   (CONJUNCTS_THEN2 (LABEL_TAC "place")
    (CONJUNCTS_THEN2 (LABEL_TAC "link") (LABEL_TAC "claim")))) THEN
  W(fun (asl,_) ->
    let boot = assoc "boot" asl and claim = assoc "claim" asl in
    let pending = MATCH_MP HT_I_LINK_PENDING (CONJ (assoc "place" asl) (assoc "link" asl)) in
    let fallback = REWRITE_RULE[ht_i_state;ht_beta_sequent] claim in
    MP_TAC (MATCH_MP HT_QUEUE_SET_SOUND (end_itlist CONJ [boot;pending;fallback]))) THEN
  REWRITE_TAC[hoare;ht_beta_sequent;FST;SND] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ht_link_aux;HT_I_INITIAL] THEN
  REWRITE_TAC[ht_initial;FST;SND] THEN ASM_MESON_TAC[HT_LINK_INITIAL]);;
