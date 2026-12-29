(* The extra state is disjoint from every ordinary write. The ordinary
   checker can preserve it as part of the caller's saved state. *)
needs "../outer-proof/export_control.ml";;

let ht_ev_save = new_definition
 `ht_ev_save pc ctx lb lc lh ids keep ns s <=>
    keep s /\ bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
    bytes_loaded s (word(pc+14613)) ht_slash_mc /\
    ht_labels ctx lb lc lh ids ns s`;;

let ht_ev_clear = new_definition
 `ht_ev_clear pc ctx lb lc lh ids writes <=>
    ALLPAIRS nonoverlapping
      [(word(pc+14603),LENGTH ht_exportgate_mc);(word(pc+14613),LENGTH ht_slash_mc);
       (word_add ctx (word 312):int64,40);(lb:int64,16*lc);(lh:int64,8*2 EXP 28);
       (ids:int64,8*(lc+1))] writes`;;

let HT_EV_LABELS = prove
 (`!pc ctx lb lc lh ids ns writes s t.
    ht_ev_clear pc ctx lb lc lh ids writes /\ ht_protected writes s t /\
    ht_labels ctx lb lc lh ids ns s ==> ht_labels ctx lb lc lh ids ns t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_clear;ALLPAIRS;ht_labels] THEN STRIP_TAC THEN
  let ws = `writes:(int64#num)list` in
  let site = `word_add ctx (word 312):int64` in
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    let same = MATCH_MP (SPECL [ws;`s:x86state`;`t:x86state`;site;`40`] HT_PROTECTED_WORDS) (CONJ th h) in
    MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] o C SPEC (REWRITE_RULE[ht_same_words] same)) [`0`;`8`;`16`;`24`;`32`])) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ht_label_fields ctx lb lc lh ids s` THEN ASM_REWRITE_TAC[ht_label_fields];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ks:int64 list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_DICTIONARY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC;
    MATCH_MP_TAC HT_MARKED_KEEP THEN MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC ws THEN ASM_REWRITE_TAC[]);;

let HT_EV_KEEP = prove
 (`!pc ctx lb lc lh ids keep ns writes.
    ht_ev_clear pc ctx lb lc lh ids writes /\
    (!u v. ht_protected writes u v ==> keep u ==> keep v) ==>
    !s t. ht_protected writes s t ==>
           ht_ev_save pc ctx lb lc lh ids keep ns s ==> ht_ev_save pc ctx lb lc lh ids keep ns t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_save] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ev_clear;ALLPAIRS] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ev_clear`)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC;ALL_TAC;MATCH_MP_TAC (SPEC_ALL HT_EV_LABELS) THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded]);;

let HT_EV_RETAIN = prove
 (`!pc ctx lb lc lh ids keep ns writes s t.
    ht_ev_clear pc ctx lb lc lh ids writes /\ ht_protected writes s t /\
    (keep s ==> keep t) /\ ht_ev_save pc ctx lb lc lh ids keep ns s ==>
    ht_ev_save pc ctx lb lc lh ids keep ns t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ev_save] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ev_clear;ALLPAIRS] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ev_clear`)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC;ALL_TAC;MATCH_MP_TAC (SPEC_ALL HT_EV_LABELS) THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded]);;

let HT_EV_MEMORY = prove
 (`!pc ctx lb lc lh ids keep ns.
    (!s t. read memory t = read memory s ==> keep s ==> keep t) ==>
    !s t. read memory t = read memory s ==>
       ht_ev_save pc ctx lb lc lh ids keep ns s ==> ht_ev_save pc ctx lb lc lh ids keep ns t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_EV_RETAIN THEN MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN
  ASM_SIMP_TAC[ht_ev_clear;ALLPAIRS;ALL;ht_protected;READ_COMPONENT_COMPOSE]);;

let HT_EV_AUX = prove
 (`!pc ctx lb lc lh ids keep ns layout stack aux.
    ht_aux_frame layout stack aux keep /\
    ht_ev_clear pc ctx lb lc lh ids (ht_writable layout (word_sub stack (word 8))) /\
    ht_ev_clear pc ctx lb lc lh ids [(word_sub stack (word 16),16)] ==>
    ht_aux_frame layout stack aux (ht_ev_save pc ctx lb lc lh ids keep ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_aux_frame] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_EV_RETAIN THEN
    MAP_EVERY EXISTS_TAC [`ht_writable layout (word_sub stack (word 8))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_wrapper_frame];
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC HT_EV_RETAIN THEN
      MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 16):int64,16)]`;`s:x86state`] THEN
      ASM_SIMP_TAC[HT_DRIVE_PROTECTED] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;

let HT_EV_QUEUE = prove
 (`!pc ctx lb lc lh ids keep ns stack aux.
    ht_queue_stable ctx stack aux keep /\ ht_ev_clear pc ctx lb lc lh ids (ht_qwrites stack ctx)
    ==> ht_queue_stable ctx stack aux (ht_ev_save pc ctx lb lc lh ids keep ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_queue_stable] THEN DISCH_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "prior") ASSUME_TAC) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "prior" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC HT_EV_RETAIN THEN
  MAP_EVERY EXISTS_TAC [`ht_qwrites stack ctx`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_queue_effect;ht_qwrites]);;
