(* The loop changes only its own pair array. In particular neither
   completed pairs nor unread pairs may alias the current two words. *)
needs "../outer-proof/soperand.ml";;

let ht_sb_regs = new_definition
 `ht_sb_regs s t <=>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ read RCX t = read RCX s /\
    read R9 t = read R9 s`;;

let ht_sb_post = new_definition
 `ht_sb_post p n s t <=> ht_sb_regs s t /\ ht_protected [(p,16*n)] s t`;;

let HT_SB_READ_KEEP = prove
 (`!s t. ht_sb_ro s t ==> ht_sb_regs s t /\ read R8 t = read R8 s /\
          read R10 t = read R10 s /\ read R11 t = read R11 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_sb_ro;ht_sb_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SB_OPEN_KEEP = prove
 (`!s t. ht_sb_open_frame s t ==> ht_sb_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_sb_open_frame;ht_sb_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SB_WRITE_KEEP = prove
 (`!p s t. ht_sb_write_frame p s t ==> ht_sb_post p 1 s t`,
  REWRITE_TAC[ht_sb_write_frame;ht_sb_regs;ht_claim_regs;ht_sb_post] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THENL
   [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_SB_RO_POST = prove
 (`!p n s t. ht_sb_regs s t /\ read memory t = read memory s ==> ht_sb_post p n s t`,
  REWRITE_TAC[ht_sb_post;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_SB_SKIP = prove
 (`!p n s t u. ht_sb_regs s t /\ read memory t = read memory s /\ ht_sb_post p n t u ==>
               ht_sb_post p n s u`,
  REWRITE_TAC[ht_sb_post;ht_sb_regs;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  MESON_TAC[]);;

let HT_SB_SPLIT = prove
 (`!p n a b. nonoverlapping (a,b) (p,16*SUC n) ==>
         nonoverlapping (a,b) (p,16*1) /\
         nonoverlapping (a,b) (word_add p (word 16):int64,16*n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_SB_JOIN = prove
 (`!p n s t u. ht_sb_post p 1 s t /\ ht_sb_post (word_add p (word 16)) n t u ==>
              ht_sb_post p (SUC n) s u`,
  REWRITE_TAC[ht_sb_post;ht_sb_regs;ht_claim_regs;ht_protected;ALL] THEN
  MESON_TAC[HT_SB_SPLIT]);;

let HT_SB_HEAD = prove
 (`!p n s t. 16*SUC n <= 2 EXP 64 /\ ht_sb_post (word_add p (word 16)) n s t ==>
    read (bytes64 p) (read memory t) = read (bytes64 p) (read memory s) /\
    read (bytes64 (word_add p (word 8))) (read memory t) =
       read (bytes64 (word_add p (word 8))) (read memory s)`,
  REWRITE_TAC[ht_sb_post;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> MP_TAC(SPECL [`p:int64`;`8`] th) THEN
     MP_TAC(SPECL [`word_add p (word 8):int64`;`8`] th)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_TAC] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_SIMP_TAC[bytes64;READ_COMPONENT_COMPOSE]);;

let HT_SB_INPUT_KEEP = prove
 (`!il p tms s t. ht_same_words (p,16*LENGTH il) s t /\ ht_sb_input tms p il s ==>
                 ht_sb_input tms p il t`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ht_sb_input];FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sb_input;ht_same_words;LENGTH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "words") STRIP_ASSUME_TAC) THEN
  USE_THEN "words" (fun th -> MAP_EVERY (fun i ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (MATCH_MP (SPEC i th)
      (ARITH_RULE (lhand(concl(SPEC i th))))))) [`0`;`8`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i:num`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun th -> MATCH_MP_TAC(SPECL [`word_add p (word 16):int64`;
    `tms:term list`;`s:x86state`;`t':x86state`] th)) THEN
  ASM_REWRITE_TAC[ht_same_words;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN USE_THEN "words" MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_sb_site = new_definition
 `ht_sb_site pc wire slots cache named types nodes tms p n s <=>
    nonoverlapping (word pc,96) (p,16*n) /\ 16*n <= 2 EXP 64 /\
    !t. ht_protected [(p,16*n)] s t ==>
        bytes_loaded t (word pc) ht_sbind_mc /\
        ht_sb_ready wire slots cache named types nodes tms t`;;

let HT_SB_SITE = prove
 (`!pc wire slots cache named types nodes tms p n s.
    ht_sb_site pc wire slots cache named types nodes tms p n s ==>
    bytes_loaded s (word pc) ht_sbind_mc /\ ht_sb_ready wire slots cache named types nodes tms s`,
  REWRITE_TAC[ht_sb_site;ht_protected] THEN MESON_TAC[]);;

let HT_SB_ADVANCE = prove
 (`!pc wire slots cache named types nodes tms p n s t.
    ht_sb_site pc wire slots cache named types nodes tms p (SUC n) s /\
    ht_sb_post p 1 s t ==>
    ht_sb_site pc wire slots cache named types nodes tms (word_add p (word 16)) n t`,
  REWRITE_TAC[ht_sb_site;ht_sb_post;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_SB_SPLIT];ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[HT_SB_SPLIT]);;

let HT_SB_UNREAD = prove
 (`!il p tms s t.
    16*SUC(LENGTH il) <= 2 EXP 64 /\ ht_sb_post p 1 s t /\
    ht_sb_input tms (word_add p (word 16)) il s
    ==> ht_sb_input tms (word_add p (word 16)) il t`,
  REWRITE_TAC[ht_sb_post] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_SB_INPUT_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `[(p:int64,16*1)]` THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;
