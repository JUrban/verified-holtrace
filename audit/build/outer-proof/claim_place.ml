(* The remaining side conditions describe concrete data, code and stack
   regions. All stack addresses here are relative to entry at offset 5422. *)
needs "../outer-proof/claim_memory.ml";;

let ht_t_place = new_definition
 `ht_t_place pc stack layout classes code cells ends room limit <=>
    ht_t_safe pc stack layout classes code cells ends room limit /\
    ht_place layout pc (word_add stack (word 8)) classes /\
    ht_claim_buffers stack cells ends room limit /\
    nonoverlapping (FST layout,216) (word(pc+5422),LENGTH ht_claims_mc) /\
    nonoverlapping (FST layout,216) (word_sub stack (word 96),104) /\
    nonoverlapping (FST layout,216) (cells,8*room) /\
    nonoverlapping (FST layout,216) (ends,8*(limit+1))`;;

let ht_t_span = new_definition
 `ht_t_span stack layout cells ends room limit a bs <=>
    ht_cursor layout (word_add stack (word 8)) a bs /\
    ht_room_for (FST layout) (ht_proof_regions (FST layout) cells ends room limit) a bs`;;

let HT_T_SPANS = prove
 (`!stack layout cells ends room limit a bs c xs rest.
    ht_t_span stack layout cells ends room limit a bs /\ ht_take_record bs = SOME(c,xs,rest)
    ==> ht_t_span stack layout cells ends room limit (word_add a (word(2 + LENGTH xs))) rest /\
        ht_t_span stack layout cells ends room limit (word_add a (word 1)) xs /\
        LENGTH xs < 2 EXP 64 - 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_t_span] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_CURSOR_RECORD (CONJ th h)))) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    ASSUME_TAC (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN
  ASM_REWRITE_TAC[ht_room_for] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN
  EXISTS_TAC `LENGTH (bs:byte list)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ht_room_for];ALL_TAC] THEN
  UNDISCH_TAC `ht_take_record bs = SOME(c,xs,rest)` THEN
  REWRITE_TAC[HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC);;

let HT_T_SPAN_CLEAR = prove
 (`!stack layout cells ends room limit a bs.
    ht_t_span stack layout cells ends room limit a bs ==>
    ALL (nonoverlapping (a,LENGTH bs)) (ht_t_writes stack (FST layout) cells ends room limit)`,
  REWRITE_TAC[ht_t_span;ht_cursor;ht_room_for;ht_scratch;ht_proof_regions;ht_t_writes;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_T_PARSE_SPACE = prove
 (`!pc stack layout classes code cells ends room limit used a bs.
    ht_t_place pc stack layout classes code cells ends room limit /\
    ht_t_span stack layout cells ends room limit a bs /\ used <= room
    ==> ht_parse_space (pc+5422) stack a bs classes (word_add cells (word(8*used))) (room-used)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_T_SPAN_CLEAR) ASSUME_TAC)) THEN
  REWRITE_TAC[ht_t_place;ht_claim_buffers;ht_t_safe;LET_DEF;LET_END_DEF;ht_t_writes;
    ht_parse_space;ALLPAIRS;ALL] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_T_READY_SPACE = prove
 (`!pc stack layout classes code cells ends room limit n.
    ht_t_place pc stack layout classes code cells ends room limit /\ n < limit ==>
    n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
        [(word(pc+5422),LENGTH ht_claims_mc);(word_add ends (word(8*SUC n)),8)] /\
    nonoverlapping (word_add ends (word(8*SUC n)),8) (word(pc+5422),LENGTH ht_claims_mc) /\
    ALL (nonoverlapping (word((pc+5422)+632),LENGTH ht_target_mc)) (ht_ready_writes stack ends n)`,
  REWRITE_TAC[ht_t_place;ht_t_safe;LET_DEF;LET_END_DEF;ht_claim_buffers;ht_t_writes;
              ht_ready_writes;ALL;ARITH_RULE `(pc+5422)+632 = pc+6054`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_T_DISJOINT = prove
 (`!pc stack layout classes code cells ends room limit n used.
    ht_t_place pc stack layout classes code cells ends room limit /\ n < limit /\ used <= room
    ==> SUC n < 2 EXP 64 /\
        nonoverlapping (FST layout,216) (word_sub stack (word 8),16) /\
        ALL (nonoverlapping (word_add (FST layout) (word 152),32))
         (ht_parse_writes stack (word_add cells (word(8*used))) (room-used)) /\
        ALL (nonoverlapping (word_add (FST layout) (word 152),32))
         (ht_ready_writes stack ends n) /\
        ALL (\r. ALL (nonoverlapping r) (ht_claim_changes (FST layout)))
         (ht_proof_regions (FST layout) cells ends room limit)`,
  REWRITE_TAC[FORALL_PAIR_THM;FST;ht_t_place;ht_claim_buffers;ht_parse_writes;ht_ready_writes;
              ht_claim_changes;ht_proof_regions;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_T_SAVED = prove
 (`!pc tos layout classes code cells ends room limit ra b x y.
    ht_t_place pc (word_sub (word_sub tos (word 24)) (word 8)) layout classes code cells ends room limit ==>
    !s t. ht_protected (ht_t_writes (word_sub (word_sub tos (word 24)) (word 8))
                             (FST layout) cells ends room limit) s t
    ==> ht_drive_saved tos ra b x y s ==> ht_drive_saved tos ra b x y t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_t_place;ht_t_safe;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "writes") THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN USE_THEN "writes" (fun th ->
    MAP_EVERY EXISTS_TAC [hd(snd(strip_comb(concl th)));`s:x86state`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "writes" (fun th ->
    let writes = hd(snd(strip_comb(concl th))) in
    let lemma = SPECL [writes;`word_sub (word_sub tos (word 24)) (word 8):int64`;
                      `40`;`8`;`32`] HT_CURSOR_SUB in
    MATCH_MP_TAC (REWRITE_RULE[WORD_RULE
     `word_add (word_sub (word_sub tos (word 24)) (word 8)) (word 8):int64 =
      word_sub tos (word 24)`] lemma)) THEN
  ASM_REWRITE_TAC[ARITH]);;
