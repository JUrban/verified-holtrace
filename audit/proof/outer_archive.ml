(* The comparison may use its entire stack frame. The proof archive
   and the limits in its header are unchanged until the commit. *)
needs "../../proof/outer_plain.ml";;
needs "../outer-proof/opaque_call.ml";;

let ht_outer_header_spec =
 `!ctx cells ends room limit writes s t.
    ht_protected writes s t /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit ==>
    read (memory :> bytes64 (word_add ctx (word 184))) t = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) t = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) t = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) t = word limit`;;

let ht_outer_archive_place = new_definition
 `ht_outer_archive_place pc stack ctx cells ends room limit <=>
    ALL (nonoverlapping (word pc,3578)) [(ht_oc_area stack,3146120)] /\
    ALL (nonoverlapping (stack,8)) [(ht_oc_area stack,3146120)] /\
    ALL (nonoverlapping (word_add ctx (word 176),8)) [(ht_oc_area stack,3146120)] /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) [(ht_oc_area stack,3146120)] /\
    ALL (nonoverlapping (cells,8*room)) [(ht_oc_area stack,3146120)] /\
    ALL (nonoverlapping (ends,8*(limit+1))) [(ht_oc_area stack,3146120)]`;;

let ht_outer_archive_spec =
 `!pc stack ra ctx cells ends used room limit tms db s t.
    ht_outer_archive_place pc stack ctx cells ends room limit /\
    used <= room /\ LENGTH db <= limit /\
    ht_ot_data pc stack ra ctx cells ends used room limit tms db s /\
    ht_protected [(ht_oc_area stack,3146120)] s t ==>
    ht_ot_data pc stack ra ctx cells ends used room limit tms db t`;;

let HT_OUTER_HEADER = prove
 (ht_outer_header_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let th = REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS
      (CONJ (CONJUNCT1 h) (CONJUNCT1(CONJUNCT2 h)))) in
    STRIP_ASSUME_TAC (CONJUNCT2(CONJUNCT2 h)) THEN
    MAP_EVERY (MP_TAC o C SPEC th) [`0`;`8`;`16`;`24`]) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_ARCHIVE = prove
 (ht_outer_archive_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_archive_place;ht_ot_data] THEN STRIP_TAC THEN
  let w = `[(ht_oc_area stack,3146120)]` and s = `s:x86state` and t = `t:x86state` in
  MP_TAC(SPECL [`ctx:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;w;s;t] HT_OUTER_HEADER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [q;w;s;t] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC])
    [`stack:int64`;`word_add ctx (word 176):int64`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_ARCHIVE_ROOM THEN MAP_EVERY EXISTS_TAC [s;`room:num`;`limit:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC w THEN ASM_REWRITE_TAC[]]);;
