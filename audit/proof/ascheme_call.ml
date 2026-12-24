(* The private arrows share one body and the same two stack words. *)
needs "../../proof/ascheme_code.ml";;

let ht_asc_site = new_definition
 `ht_asc_site layout pc stack <=>
    ht_ty_site layout ((pc+66)+20) 110 (word_sub stack (word 8)) /\
    nonoverlapping (word pc,196) (word_sub stack (word 8),8) /\
    ht_known_clear layout [(word_sub stack (word 8),8)] /\
    ALL (nonoverlapping (word pc,196)) (ht_chn_writes layout stack) /\
    ALL (nonoverlapping (stack,8)) (ht_chn_writes layout stack)`;;

let ht_asc_base = new_definition
 `ht_asc_base s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s`;;

let ht_asc_frame = new_definition
 `ht_asc_frame layout stack s t <=>
    ht_asc_base s t /\ ht_protected (ht_chn_writes layout stack) s t`;;

let HT_ASC_PUSH = prove
 (`!stack s t. ht_asc_push stack s t ==>
    ht_asc_base s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_asc_push;ht_asc_base] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_ASC_EXIT = prove
 (`!s t. ht_asc_exit s t ==>
    ht_asc_base s t /\ read RAX t = read RAX s /\ read R11 t = read R11 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_asc_exit;ht_asc_base] THEN HT_READ_FRAME_TAC);;

let HT_ASC_LINK = prove
 (`!layout stack s t u.
    ht_asc_push stack s t /\ ht_tf_frame layout (word_sub stack (word 8)) t u ==>
    ht_asc_frame layout stack s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ASC_PUSH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_frame]) THEN
  REWRITE_TAC[ht_asc_frame;ht_asc_base;ht_chn_writes;ht_protected;ALL] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ht_chn_regs;ht_asc_base;ALL]) THEN ASM_MESON_TAC[]);;

let HT_ASC_TRANS = prove
 (`!layout stack s t u. ht_asc_frame layout stack s t /\ ht_asc_frame layout stack t u ==>
    ht_asc_frame layout stack s u`,
  REWRITE_TAC[ht_asc_frame;ht_asc_base;ht_protected] THEN MESON_TAC[]);;

let HT_ASC_TAIL = prove
 (`!layout stack s t u. ht_asc_frame layout stack s t /\ ht_asc_exit t u ==>
    ht_asc_frame layout stack s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ASC_EXIT) THEN
  REWRITE_TAC[ht_asc_frame;ht_asc_base;ht_protected;READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_asc_frame;ht_asc_base;ht_protected;READ_COMPONENT_COMPOSE]) THEN
  ASM_MESON_TAC[]);;

let ht_asc_state = new_definition
 `ht_asc_state pc stack ra layout off x0 z l r s <=>
    ht_asc_regs pc stack off x0 z l r s /\
    read (memory :> bytes64 stack) s = ra /\ read RBX s = FST layout`;;

let ht_asc_call_spec =
 `!prior old layout us vs pc stack ra off x0 z l r next i j zz ll rr x y.
    ht_asc_site layout pc stack /\ ht_asc_move pc stack off x0 z l r next i j zz ll rr /\
    prior (val i) x /\ prior (val j) y ==>
    ensures x86
     (\s. ht_asc_state pc stack ra layout off x0 z l r s /\ ht_known prior old layout us vs s)
     (\s. ht_asc_state pc stack ra layout next (read RAX s) zz ll rr s /\
          (read RAX s = word 0 \/ ht_known (ht_add_graph prior (val(read RAX s)) (Fun x y)) old layout us vs s))
     (ht_asc_frame layout stack)`;;

let HT_ASC_CALL = prove
 (ht_asc_call_spec,
  REWRITE_TAC[ht_asc_site;ensures;ht_asc_state] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (HT_CHAIN_TAC o GEN_REWRITE_RULE I [ht_asc_move]) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ASC_PUSH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_base]) THEN
  MP_TAC (SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`val(i:int64)`;`x:type`;`val(j:int64)`;`y:type`;`pc+66`;
    `word_sub stack (word 8):int64`;`word(pc+next):int64`] HT_TYFUN_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_ASCHEME_BYTES) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub stack (word 8):int64,8)]`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[ht_chn_answer;WORD_RULE `word_add (word_sub a (word 8)) (word 8):int64 = a`]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_frame]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_regs]) THEN
  SUBGOAL_THEN `ht_asc_frame layout stack s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ASC_LINK THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_frame]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_regs]) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_asc_regs] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE(ISPECL [`[(word pc:int64,LENGTH ht_ascheme_mc)]`;
       `ht_chn_writes layout stack`;`\s. bytes_loaded s (word pc) ht_ascheme_mc`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_BYTES_FOOTPRINT;fst HT_ASCHEME_EXEC];
    MATCH_MP_TAC (BETA_RULE(ISPECL [`[(stack:int64,8)]`;
       `ht_chn_writes layout stack`;`\s. read (memory :> bytes64 stack) s = ra`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_WORD_FOOTPRINT]]);;
