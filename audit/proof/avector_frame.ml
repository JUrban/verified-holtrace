(* The order and lookup calls share their return word. The lookup
   has one nested call and an array of n IDs. Type construction only
   starts after both calls succeed. *)
needs "../../proof/avector_code.ml";;

let ht_av_writes = new_definition
 `ht_av_writes stack arr n =
    [(word_sub stack (word 16):int64,16);(arr:int64,8*n)]`;;

let ht_av_frame = new_definition
 `ht_av_frame stack arr n s t <=>
    ht_claim_regs s t /\ read RBP t = read RBP s /\ ht_protected (ht_av_writes stack arr n) s t`;;

let ht_av_exit = new_definition
 `ht_av_exit layout stack arr n s t <=>
    ht_claim_regs s t /\ read RBP t = read RBP s /\
    ht_protected (APPEND (ht_av_writes stack arr n) (ht_chn_writes layout stack)) s t`;;

let HT_AV_TRANS = prove
 (`!stack arr n s t u. ht_av_frame stack arr n s t /\ ht_av_frame stack arr n t u ==>
    ht_av_frame stack arr n s u`,
  REWRITE_TAC[ht_av_frame;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_AV_TAIL = prove
 (`!layout stack arr n s t u. ht_av_frame stack arr n s t /\ ht_chn_frame layout stack t u ==>
    ht_av_exit layout stack arr n s u`,
  REWRITE_TAC[ht_av_frame;ht_av_exit;ht_chn_frame;ht_chn_regs;ht_claim_regs;ht_protected;ALL_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_AV_WIDEN = prove
 (`!layout stack arr n s t. ht_av_frame stack arr n s t ==> ht_av_exit layout stack arr n s t`,
  REWRITE_TAC[ht_av_frame;ht_av_exit;ht_protected;ALL_APPEND] THEN MESON_TAC[]);;

let HT_AV_PUSH = prove
 (`!stack arr n s t. ht_va_push stack s t ==> ht_av_frame stack arr n s t`,
  REWRITE_TAC[ht_av_frame;ht_claim_regs;ht_av_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs;ht_protected;ALL] o
    MATCH_MP HT_VA_PUSH_KEEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_AV_STATIC = prove
 (`!stack arr n s t. ht_chn_regs s t /\ read memory t = read memory s ==> ht_av_frame stack arr n s t`,
  REWRITE_TAC[ht_av_frame;ht_claim_regs;ht_chn_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AV_NESTED = prove
 (`!stack arr n s t. ht_va_frame (word_sub stack (word 8)) arr n s t ==> ht_av_frame stack arr n s t`,
  REWRITE_TAC[ht_av_frame;ht_va_frame;ht_va_writes;ht_av_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_AV_SUB = prove
 (`!rs stack arr n. ALLPAIRS nonoverlapping rs (ht_av_writes stack arr n)
    ==> ALLPAIRS nonoverlapping rs (ht_va_writes (word_sub stack (word 8)) arr n)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ALLPAIRS;ALL;ht_av_writes;ht_va_writes;FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  NONOVERLAPPING_TAC);;

let HT_AV_CLEAR = prove
 (`!layout stack arr n. ht_known_clear layout (ht_av_writes stack arr n)
    ==> ht_known_clear layout (ht_va_writes (word_sub stack (word 8)) arr n)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear] THEN MESON_TAC[HT_AV_SUB]);;

let ht_av_site = new_definition
 `ht_av_site pc stack arr layout a xs row n <=>
    ht_chn_site layout (pc+27) stack /\ ht_chn_room layout stack arr n /\
    ht_space layout /\ ht_known_clear layout (ht_av_writes stack arr n) /\
    n <= 2 EXP 61 /\ LENGTH (xs:byte list) < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(word pc,412);(stack,8);(a,LENGTH xs);(row,16*n)] (ht_av_writes stack arr n) /\
    nonoverlapping (word_sub stack (word 16),16) (arr,8*n)`;;

let HT_AV_ROOM = prove
 (`!pc stack arr layout a xs row n. ht_av_site pc stack arr layout a xs row n ==>
    nonoverlapping (word pc,412) (word_sub stack (word 8),8) /\
    ht_known_clear layout (ht_va_writes (word_sub stack (word 8)) arr n) /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_va_writes (word_sub stack (word 8)) arr n) /\
    ht_va_room (pc+256) (word_sub stack (word 8)) arr n /\
    ALLPAIRS nonoverlapping [(a,LENGTH xs);(row,16*n)] (ht_va_writes (word_sub stack (word 8)) arr n)`,
  REWRITE_TAC[ht_av_site;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AV_CLEAR) THEN
  ASM_REWRITE_TAC[ht_va_room] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_av_writes;ALL]) THEN
  ASM_REWRITE_TAC[ht_va_writes;ALL] THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_av_env = new_definition
 `ht_av_env pc stack ra layout prior old tys tms a xs vs row s <=>
    bytes_loaded s (word pc) ht_avector_mc /\ read (memory :> bytes64 stack) s = ra /\
    ht_known prior old layout tys tms s /\ ht_ds_rows a xs vs row s`;;

let HT_AV_KEEP = prove
 (`!pc stack ra arr layout prior old tys tms a xs vs row s t.
    ht_av_site pc stack arr layout a xs row (LENGTH vs) /\
    ht_av_env pc stack ra layout prior old tys tms a xs vs row s /\
    ht_av_frame stack arr (LENGTH vs) s t ==>
    ht_av_env pc stack ra layout prior old tys tms a xs vs row t`,
  REWRITE_TAC[ht_av_site;ht_av_env;ht_av_frame;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;GSYM ht_input]) THEN
    REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_av_writes stack arr (LENGTH(vs:string list))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_AVECTOR_EXEC];
    MP_TAC(SPECL [`ht_av_writes stack arr (LENGTH(vs:string list))`;`s:x86state`;`t:x86state`;
      `stack:int64`;`8`] HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL];
    MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`ht_av_writes stack arr (LENGTH(vs:string list))`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(a:int64,LENGTH(xs:byte list));(row:int64,16*LENGTH(vs:string list))]`;
       `ht_av_writes stack arr (LENGTH(vs:string list))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS]]);;
