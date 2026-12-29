(* The stamp call temporarily owns one saved word and one return
   address. They are dead when the scheme constructor takes over. *)
needs "../../proof/atypes_code.ml";;

let ht_at_top = new_definition
 `ht_at_top stack = [(word_sub stack (word 8):int64,8);(word_sub stack (word 16),8)]`;;

let ht_at_inner = new_definition
 `ht_at_inner layout stack =
    APPEND (ht_at_top stack) (ht_chn_writes layout (ht_at_stack stack))`;;

let ht_at_writes = new_definition
 `ht_at_writes layout stack = APPEND (ht_at_inner layout stack) (ht_chn_writes layout stack)`;;

let ht_at_site = new_definition
 `ht_at_site layout pc stack <=>
    ht_space layout /\ ht_ts_site layout (pc+254) (ht_at_stack stack) /\
    ht_asc_site layout (pc+58) stack /\ ht_known_clear layout (ht_at_top stack) /\
    ALL (nonoverlapping (word pc,406)) (ht_at_inner layout stack) /\
    ALL (nonoverlapping (stack,8)) (ht_at_inner layout stack) /\
    ALL (nonoverlapping (word_add (FST layout) (word 472),8)) (ht_at_inner layout stack) /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_chn_writes layout (ht_at_stack stack))`;;

let ht_at_frame = new_definition
 `ht_at_frame layout stack s t <=> ht_asc_base s t /\ ht_protected (ht_at_writes layout stack) s t`;;

let HT_AT_PUSH = prove
 (`!stack s t. ht_at_push stack s t ==>
    ht_asc_base s t /\ read R14 t = read R14 s /\ ht_protected (ht_at_top stack) s t`,
  REWRITE_TAC[ht_at_push;ht_at_top;ht_asc_base] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AT_POP = prove
 (`!s t. ht_at_pop s t ==> ht_asc_base s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_at_pop;ht_asc_base] THEN HT_READ_FRAME_TAC);;

let HT_AT_INNER = prove
 (`!layout stack s t u. ht_at_push stack s t /\ ht_chn_frame layout (ht_at_stack stack) t u ==>
    ht_asc_base s u /\ read R14 u = read R14 s /\ ht_protected (ht_at_inner layout stack) s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AT_PUSH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_frame]) THEN
  REWRITE_TAC[ht_asc_base;ht_at_inner;ht_protected;ALL_APPEND] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ht_chn_regs;ht_asc_base]) THEN ASM_MESON_TAC[]);;

let HT_AT_SMALL = prove
 (`!layout stack s t. ht_asc_base s t /\ ht_protected (ht_at_inner layout stack) s t ==>
    ht_at_frame layout stack s t`,
  REWRITE_TAC[ht_at_frame;ht_at_writes;ht_protected;ALL_APPEND] THEN MESON_TAC[]);;

let HT_AT_TAIL = prove
 (`!layout stack s t u. ht_at_frame layout stack s t /\ ht_at_pop t u ==>
    ht_at_frame layout stack s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AT_POP) THEN
  REWRITE_TAC[ht_at_frame;ht_asc_base;ht_protected;READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_at_frame;ht_asc_base;ht_protected;READ_COMPONENT_COMPOSE]) THEN
  ASM_MESON_TAC[]);;

let HT_AT_LAST = prove
 (`!layout stack s t u. ht_at_frame layout stack s t /\ ht_asc_frame layout stack t u ==>
    ht_at_frame layout stack s u`,
  REWRITE_TAC[ht_at_frame;ht_asc_frame;ht_asc_base;ht_protected;ht_at_writes;ALL_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_AT_WORD = prove
 (`!ws a x s t.
    ht_protected ws s t /\ ALL (nonoverlapping (a,8)) ws /\
    read (memory :> bytes64 a) s = x ==> read (memory :> bytes64 a) t = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    MP_TAC (MATCH_MP HT_PROTECTED_WORDS (CONJ h g)))) THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL;WORD_ADD_0]);;

let HT_AT_CODE = prove
 (`!ws pc s t. ht_protected ws s t /\ ALL (nonoverlapping (word pc,406)) ws /\
    bytes_loaded s (word pc) ht_atypes_mc ==> bytes_loaded t (word pc) ht_atypes_mc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`[(word pc:int64,LENGTH ht_atypes_mc)]`;
    `ws:(int64#num)list`;`\s. bytes_loaded s (word pc) ht_atypes_mc`;
    `s:x86state`;`t:x86state`] HT_FRAME)) THEN
  ASM_REWRITE_TAC[HT_BYTES_FOOTPRINT;ALLPAIRS;fst HT_ATYPES_EXEC]);;
