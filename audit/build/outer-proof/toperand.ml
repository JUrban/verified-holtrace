(* The type binding queue can be overwritten one pair at a time. *)
needs "../outer-proof/tbind.ml";;

let ht_tb_input = new_recursive_definition list_RECURSION
 `(ht_tb_input tys p [] s <=> T) /\
  (ht_tb_input tys p (CONS (q:type#type) il) s <=>
     (?i j. ht_slot tys i (SND q) /\ ht_slot tys j (FST q) /\
        read (memory :> bytes64 p) s = word i /\
        read (memory :> bytes64 (word_add p (word 8))) s = word j) /\
     ht_tb_input tys (word_add p (word 16)) il s)`;;

let ht_tb_input_spec =
 `!ps il tys p s. ht_pair_slots tys ps il /\
    ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s ==>
    LENGTH il = LENGTH ps /\ ht_tb_input tys p il s`;;

let ht_tb_elements_spec =
 `!ps il tys p s. ht_pair_slots tys ps il /\
    (!i. i < LENGTH(ht_pair_ids ps) ==>
         read (memory :> bytes64 (word_add p (word(8*i)))) s = word(EL i (ht_pair_ids ps))) ==>
    LENGTH il = LENGTH ps /\ ht_tb_input tys p il s`;;

let HT_TB_ELEMENTS = prove
 (ht_tb_elements_spec,
  REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ALL2;LENGTH;ht_pair_ids;ht_tb_input] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "read")) THEN
  SUBGOAL_THEN `(?i j. ht_slot tys i (SND (a0:type#type)) /\ ht_slot tys j (FST a0) /\
        read (memory :> bytes64 p) s = word i /\
        read (memory :> bytes64 (word_add p (word 8))) s = word j)` ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`FST(h:num#num)`;`SND(h:num#num)`] THEN
    USE_THEN "read" (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `SUC 0` th)) THEN
    REWRITE_TAC[LT_0;LT_SUC;EL;HD;TL;MULT_CLAUSES;WORD_ADD_0;
                    ARITH_RULE `8*SUC 0=8`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SUC_INJ] THEN FIRST_ASSUM (fun th -> MATCH_MP_TAC
    (SPECL [`a1:(type#type)list`;`tys:type list`;`word_add p (word 16):int64`;`s:x86state`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REMOVE_THEN "read" (MP_TAC o SPEC `SUC(SUC i)`) THEN
  ASM_REWRITE_TAC[LT_SUC;EL;TL;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `8*SUC(SUC i) = 16 + 8*i`]);;

let HT_TB_INPUT = prove
 (ht_tb_input_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL HT_TB_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int64`;`0`;`ht_pair_ids ps`;`s:x86state`;`i:num`] HT_INTERVAL_GET) THEN
  ASM_REWRITE_TAC[ht_interval;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0]);;

let HT_TB_INPUT_KEEP = prove
 (`!il p tys s t. ht_same_words (p,16*LENGTH il) s t /\ ht_tb_input tys p il s ==>
                 ht_tb_input tys p il t`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ht_tb_input];FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tb_input;ht_same_words;LENGTH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "words") STRIP_ASSUME_TAC) THEN
  USE_THEN "words" (fun th -> MAP_EVERY (fun i ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (MATCH_MP (SPEC i th)
      (ARITH_RULE (lhand(concl(SPEC i th))))))) [`0`;`8`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i:num`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun th -> MATCH_MP_TAC(SPECL [`word_add p (word 16):int64`;
    `tys:type list`;`s:x86state`;`t':x86state`] th)) THEN
  ASM_REWRITE_TAC[ht_same_words;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN USE_THEN "words" MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_tb_ready = new_definition
 `ht_tb_ready tb slots types tys s <=>
    !i t. ht_slot tys i t ==>
      ?x key. read (memory :> bytes64 (ht_cell slots (val(word i:int64)))) s = x /\
         read (memory :> bytes64 (ht_key_addr tb x)) s = key /\
         types (val x) t /\ (word_ushr key 62 = word 1 ==> ht_typevar t)`;;

let ht_tb_site = new_definition
 `ht_tb_site pc tb slots types tys p n s <=>
    nonoverlapping (word pc,69) (p,16*n) /\ 16*n <= 2 EXP 64 /\
    !t. ht_protected [(p,16*n)] s t ==>
        bytes_loaded t (word pc) ht_tbind_mc /\
        ht_tb_ready tb slots types tys t`;;

let HT_TB_SITE = prove
 (`!pc tb slots types tys p n s.
    ht_tb_site pc tb slots types tys p n s ==>
    bytes_loaded s (word pc) ht_tbind_mc /\ ht_tb_ready tb slots types tys s`,
  REWRITE_TAC[ht_tb_site;ht_protected] THEN MESON_TAC[]);;

let HT_TB_ADVANCE = prove
 (`!pc tb slots types tys p n s t.
    ht_tb_site pc tb slots types tys p (SUC n) s /\
    ht_sb_post p 1 s t ==>
    ht_tb_site pc tb slots types tys (word_add p (word 16)) n t`,
  REWRITE_TAC[ht_tb_site;ht_sb_post;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_SB_SPLIT];ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[HT_SB_SPLIT]);;

let HT_TB_UNREAD = prove
 (`!il p tys s t.
    16*SUC(LENGTH il) <= 2 EXP 64 /\ ht_sb_post p 1 s t /\
    ht_tb_input tys (word_add p (word 16)) il s
    ==> ht_tb_input tys (word_add p (word 16)) il t`,
  REWRITE_TAC[ht_sb_post] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TB_INPUT_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `[(p:int64,16*1)]` THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;
