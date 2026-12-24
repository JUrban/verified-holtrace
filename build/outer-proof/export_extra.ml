(* The ordinary checker can carry an extra read-only predicate, such
   as the supplied target. Each write class must preserve it. *)
needs "../outer-proof/export_keep.ml";;

let ht_ev_extra = new_definition
 `ht_ev_extra more keep s <=> keep s /\ more s`;;

let ht_ev_safe = new_definition
 `ht_ev_safe more writes <=>
    !s t. ht_protected writes s t ==> more s ==> more t`;;

let HT_EXTRA_TRUE = prove
 (`(!keep:x86state->bool. ht_ev_extra (\s. T) keep = keep) /\
   (!writes. ht_ev_safe (\s. T) writes)`,
  REWRITE_TAC[FUN_EQ_THM;ht_ev_extra;ht_ev_safe]);;

let HT_EXTRA_KEEP = prove
 (`!more keep writes. ht_ev_safe more writes /\
    (!u v. ht_protected writes u v ==> keep u ==> keep v)
    ==> !s t. ht_protected writes s t ==> ht_ev_extra more keep s ==> ht_ev_extra more keep t`,
  REWRITE_TAC[ht_ev_safe;ht_ev_extra] THEN MESON_TAC[]);;

let HT_EXTRA_MEMORY = prove
 (`!more keep. ht_ev_safe more [] /\
    (!u v. read memory v = read memory u ==> keep u ==> keep v)
    ==> !s t. read memory t = read memory s ==> ht_ev_extra more keep s ==> ht_ev_extra more keep t`,
  REWRITE_TAC[ht_ev_safe;ht_ev_extra;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_EXTRA_AUX = prove
 (`!more layout stack aux keep.
    ht_aux_frame layout stack aux keep /\
    ht_ev_safe more (ht_writable layout (word_sub stack (word 8))) /\
    ht_ev_safe more [(word_sub stack (word 16),16)] ==>
    ht_aux_frame layout stack aux (ht_ev_extra more keep)`,
  REWRITE_TAC[ht_ev_safe;ht_ev_extra;ht_aux_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_ev_extra] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_ev_extra] THEN ASM_MESON_TAC[ht_wrapper_frame];
    REWRITE_TAC[ht_ev_extra] THEN ASM_MESON_TAC[HT_DRIVE_PROTECTED]]);;

let HT_EXTRA_QUEUE = prove
 (`!more stack ctx aux keep.
    ht_queue_stable ctx stack aux keep /\ ht_ev_safe more (ht_qwrites stack ctx)
    ==> ht_queue_stable ctx stack aux (ht_ev_extra more keep)`,
  REWRITE_TAC[ht_queue_stable;ht_ev_safe;ht_ev_extra] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prior") ASSUME_TAC) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "prior" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_queue_effect;ht_qwrites]);;

let ht_ev_safe_for = new_definition
 `ht_ev_safe_for allow stack layout cells ends room limit pool base cap more <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    let sp' = word_sub sp (word 16) in
    let safe = ht_ev_safe more in
    safe [] /\ safe [(word_sub stack (word 32),32)] /\
    safe [(word_sub body (word 16),16)] /\
    (allow ==> safe (ht_writable layout sp)) /\
    safe (ht_qwrites body ctx) /\
    safe (ht_sq_writes sp ctx base cap) /\
    safe (ht_t_writes sp ctx cells ends room limit) /\
    safe (ht_pc_writes sp' pool) /\
    safe (ht_iv_writes sp' base cap)`;;

let HT_EV_SAFE_ALL = new_definition
 `ht_ev_safe_area stack layout cells ends room limit pool base cap more <=>
    ht_ev_safe_for T stack layout cells ends room limit pool base cap more`;;

let ht_ev_safe_area = REWRITE_RULE[ht_ev_safe_for;LET_DEF;LET_END_DEF] HT_EV_SAFE_ALL;;

let HT_EXTRA_DRIVE = prove
 (`!pc ctx lb lc lh ids keep ns more stack aux.
    ht_aux_drive stack aux keep /\
    ht_ev_clear pc ctx lb lc lh ids [(word_sub stack (word 16),16)] /\
    ht_ev_safe more [(word_sub stack (word 16),16)] ==>
    ht_aux_drive stack aux (ht_ev_save pc ctx lb lc lh ids (ht_ev_extra more keep) ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_aux_drive] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HT_EV_RETAIN THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 16):int64,16)]`;`s:x86state`] THEN
    ASM_SIMP_TAC[HT_DRIVE_PROTECTED] THEN ASM_MESON_TAC[ht_ev_extra;ht_ev_safe;HT_DRIVE_PROTECTED];
    ASM_MESON_TAC[]]);;
