(* The untrusted input and expected theorem occupy separate byte spans.
   Protect the two extra context words and the actual token buffer. *)
needs "../outer-proof/expect_return.ml";;
needs "../outer-proof/export_step.ml";;

let ht_sg_goal = new_definition
 `ht_sg_goal ctx ptr ws s <=>
    read (memory :> bytes64 (word_add ctx (word 352))) s = ptr /\
    read (memory :> bytes64 (word_add ctx (word 360))) s = word(LENGTH ws) /\
    ht_ex_words ptr ws s`;;

let ht_sg_clear = new_definition
 `ht_sg_clear ctx ptr ws writes <=>
    ALL (nonoverlapping (word_add ctx (word 352):int64,16)) writes /\
    ALL (nonoverlapping (ptr:int64,2 * LENGTH(ws:int16 list))) writes`;;

let HT_SG_SUB = prove
 (`!writes ptr n. ALL (nonoverlapping (ptr:int64,2 * SUC n)) writes ==>
    ALL (nonoverlapping (ptr,2)) writes /\
    ALL (nonoverlapping (word_add ptr (word 2),2*n)) writes`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP th))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_SG_WORDS = prove
 (`!ws writes s u ptr.
    ht_protected writes s u /\ ALL (nonoverlapping (ptr,2 * LENGTH ws)) writes /\
    ht_ex_words ptr ws s ==> ht_ex_words ptr ws u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ex_words;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_SUB) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `read (memory :> bytes(ptr,2)) u = read (memory :> bytes(ptr,2)) s` MP_TAC THENL
     [FIRST_ASSUM (MATCH_MP_TAC o REWRITE_RULE[ht_protected] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_protected`)) THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `read (memory :> bytes16 ptr) s = h` THEN
      REWRITE_TAC[bytes16;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]];
    FIRST_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_SG_KEEP = prove
 (`!ctx ptr ws writes s t.
    ht_sg_clear ctx ptr ws writes /\ ht_protected writes s t /\ ht_sg_goal ctx ptr ws s
    ==> ht_sg_goal ctx ptr ws t`,
  REWRITE_TAC[ht_sg_clear;ht_sg_goal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    let same = MATCH_MP (SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;
      `word_add ctx (word 352):int64`;`16`] HT_PROTECTED_WORDS) (CONJ th h) in
    MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] o C SPEC (REWRITE_RULE[ht_same_words] same)) [`0`;`8`])) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SG_WORDS THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;
