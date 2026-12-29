(* The theorem archive survives declarations, pending-rule writes and
   the driver stack frame. Existing term slots remain valid on extension. *)
needs "../../proof/claim_loop.ml";;
needs "../../proof/footprint.ml";;

let ht_proof_regions = new_definition
 `ht_proof_regions (ctx:int64) (cells:int64) (ends:int64) room limit =
     [(word_add ctx (word 184),32);(cells,8*room);(ends,8*(limit+1))]`;;

let ht_proof_clear = new_definition
 `ht_proof_clear ctx pc cells ends room limit code writes <=>
    ALL (nonoverlapping (word(pc+5422),LENGTH ht_claims_mc)) writes /\
    ALL (nonoverlapping (word(pc+6054),LENGTH ht_target_mc)) writes /\
    ALL (nonoverlapping (word(pc+6439),LENGTH(code:byte list))) writes /\
    ALL (\r. ALL (nonoverlapping r) writes) (ht_proof_regions ctx cells ends room limit)`;;

let HT_ARCHIVE_ROOM = prove
 (`!cells ends used tms db s t room limit.
    ht_archive cells ends used tms db s /\ used <= room /\ LENGTH db <= limit /\
    ht_same_words (cells,8*room) s t /\ ht_same_words (ends,8*(limit+1)) s t ==>
    ht_archive cells ends used tms db t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_same_words] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_same_words] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_store_keep_spec =
 `!ctx cells ends room limit tms db s t writes.
    ht_proof_store ctx cells ends room limit tms db s /\
    ht_protected writes s t /\
    ALL (\r. ALL (nonoverlapping r) writes) (ht_proof_regions ctx cells ends room limit)
    ==> ht_proof_store ctx cells ends room limit tms db t`;;

let HT_STORE_FOOTPRINT = prove
 (`!ctx cells ends room limit tms db.
    ht_footprint (ht_proof_regions ctx cells ends room limit)
      (ht_proof_store ctx cells ends room limit tms db)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_footprint;ht_proof_regions] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[ALL] o MATCH_MP HT_AGREE_RANGES) MP_TAC) THEN
  DISCH_THEN(LABEL_TAC "store") THEN DISCH_THEN(CONJUNCTS_THEN2
     (fun h -> MAP_EVERY (MP_TAC o C SPEC (REWRITE_RULE[ht_same_words] h))
         [`0`;`8`;`16`;`24`]) MP_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REMOVE_THEN "store" MP_TAC THEN REWRITE_TAC[ht_proof_store] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `used:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_ARCHIVE_ROOM THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`room:num`;`limit:num`] THEN
  ASM_REWRITE_TAC[]);;

let HT_STORE_KEEP = prove
 (ht_store_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_proof_regions;ALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
    [`ht_proof_regions ctx cells ends room limit`;`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_STORE_FOOTPRINT] THEN ASM_REWRITE_TAC[ht_proof_regions;ALLPAIRS]);;

let HT_PROOF_KEEP = prove
 (`!ctx pc cells ends room limit code writes s t q ps.
    ht_proof_clear ctx pc cells ends room limit code writes /\ ht_protected writes s t /\
    ht_proof_aux ctx pc cells ends room limit code q ps s ==>
    ht_proof_aux ctx pc cells ends room limit code q ps t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_proof_aux;ht_proof_clear;bytes_loaded;GSYM ht_input] THEN
  MESON_TAC[HT_PROTECTED_INPUT;HT_STORE_KEEP]);;

let HT_STORE_EXTEND = prove
 (`!ctx cells ends room limit tms db s tm.
     ht_proof_store ctx cells ends room limit tms db s ==>
     ht_proof_store ctx cells ends room limit (CONS tm tms) db s`,
  REWRITE_TAC[ht_proof_store] THEN MESON_TAC[HT_ARCHIVE_EXTEND]);;

let ht_proof_advance_spec =
 `!ctx pc cells ends room limit code s st st' a bs q rest ps k xs.
    ~(k = 116) /\ ht_advance (CONS k xs) st = SOME st' /\
    ht_proof_aux ctx pc cells ends room limit code (a,bs,st) ps s ==>
    ht_proof_aux ctx pc cells ends room limit code (q,rest,st') ps s`;;

let HT_PROOF_ADVANCE = prove
 (ht_proof_advance_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_proof_aux] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `~(ht_kind (CONS k xs) = 3)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_kind;HD] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_advance] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;option_INJ;option_DISTINCT;PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_STORE_EXTEND]);;

let ht_proof_place = new_definition
 `ht_proof_place layout pc stack cells ends room limit code <=>
    ht_proof_clear (FST layout) pc cells ends room limit code
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_proof_clear (FST layout) pc cells ends room limit code
      [(word_sub (word_sub stack (word 24)) (word 16),16)] /\
    ht_proof_clear (FST layout) pc cells ends room limit code
      [(word_sub stack (word 32),32)] /\
    ht_proof_clear (FST layout) pc cells ends room limit code
      (ht_qwrites (word_sub stack (word 24)) (FST layout))`;;

let ht_proof_pending_spec =
 `!layout pc stack cells ends room limit code.
    ht_proof_place layout pc stack cells ends room limit code ==>
    ht_aux_pending layout stack (ht_proof_aux (FST layout) pc cells ends room limit code)`;;

let HT_PROOF_PENDING = prove
 (ht_proof_pending_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_proof_place;ht_aux_pending;ht_other_stable] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC HT_ADVANCES_PLAIN THEN BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_wrapper_frame]) THEN
    ASM_MESON_TAC[HT_PROOF_KEEP;HT_PROOF_ADVANCE;HT_POLICY_DECL];
    ASM_MESON_TAC[HT_PROOF_KEEP;HT_DRIVE_PROTECTED];
    ASM_MESON_TAC[HT_PROOF_KEEP;HT_INIT_PROTECTED];
    DISCH_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_queue_effect;GSYM ht_qwrites]) THEN
    ASM_MESON_TAC[HT_PROOF_KEEP;HT_PROOF_ADVANCE;HT_POLICY_FIXED;ht_fixed_opcode]]);;

let ht_claims_blank = new_definition
 `ht_claims_blank ctx pc cells ends room limit code s <=>
    bytes_loaded s (word(pc+5422)) ht_claims_mc /\
    bytes_loaded s (word(pc+6054)) ht_target_mc /\
    bytes_loaded s (word(pc+6439)) code /\
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
    read (memory :> bytes64 ends) s = word 0`;;

let HT_PROOF_INITIAL = prove
 (`!ctx pc cells ends room limit code s.
    ht_claims_blank ctx pc cells ends room limit code s ==>
    !q body. ht_proof_aux ctx pc cells ends room limit code (q,body,ht_initial) [] s`,
  REWRITE_TAC[ht_claims_blank;ht_proof_aux;ht_initial;ht_proof_store;LENGTH;LE_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[HT_ARCHIVE_EMPTY;LE_0]);;

let HT_CHECK_SAVED = prove
 (`!stack ra b x y s t. read memory t = read memory s ==>
    ht_drive_saved stack ra b x y s ==> ht_drive_saved stack ra b x y t`,
  REWRITE_TAC[ht_drive_saved;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let ht_eight_prefix_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit code.
    ht_queue_boot a bs layout pc stack classes (ht_proof_regions (FST layout) cells ends room limit) /\
    ht_proof_place layout pc stack cells ends room limit code /\
    ht_t_contract pc (word_sub stack (word 24)) (FST layout)
      (ht_check_state pc (word_sub stack (word 24)) layout classes
        (ht_proof_regions (FST layout) cells ends room limit)
        cells ends room limit code (ht_drive_saved stack ra b x y))
      (ht_drive_saved stack ra b x y)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_claims_blank (FST layout) pc cells ends room limit code s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_EIGHT_PREFIX = prove
 (ht_eight_prefix_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "boot")
   (CONJUNCTS_THEN2 (LABEL_TAC "place") (LABEL_TAC "claim"))) THEN
  W(fun (asl,_) ->
    let boot = assoc "boot" asl and claim = assoc "claim" asl in
    let space = CONJUNCT1(REWRITE_RULE[ht_place]
      (CONJUNCT1(CONJUNCT2(CONJUNCT1(REWRITE_RULE[ht_queue_boot;ht_boot] boot))))) in
    let pending = MATCH_MP HT_PROOF_PENDING (assoc "place" asl) in
    let saved = SPECL [`stack:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`] HT_CHECK_SAVED in
    let fallback = REWRITE_RULE[ht_check_state;ht_beta_sequent]
      (MATCH_MP HT_CHECK_FALLBACK (end_itlist CONJ [space;saved;claim])) in
    MP_TAC (MATCH_MP HT_QUEUE_SET_SOUND (end_itlist CONJ [boot;pending;fallback]))) THEN
  REWRITE_TAC[hoare;ht_beta_sequent;FST;SND] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HT_PROOF_INITIAL]);;
