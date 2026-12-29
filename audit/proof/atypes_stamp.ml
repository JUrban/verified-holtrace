(* The stamp comes from the operator number and a live ID for Bool. *)
needs "../../proof/atypes_frame.ml";;

let ht_at_entry = new_definition
 `ht_at_entry pc stack ra ctx k args u s <=>
    bytes_loaded s (word pc) ht_atypes_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read RAX s = word k /\ read R11 s = args /\ read R14 s = word u`;;

let ht_at_resume = new_definition
 `ht_at_resume pc stack ra ctx args u mark s <=>
    bytes_loaded s (word pc) ht_atypes_mc /\ read RIP s = word(pc+35) /\
    read RSP s = word_sub stack (word 8) /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = args /\
    read RBX s = ctx /\ read R14 s = word u /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word mark`;;

let ht_at_stamp_spec =
 `!prior old layout us vs pc stack ra ds rs ptr mark k args u.
    ht_at_site layout pc stack /\ k < 2 EXP 64 ==>
    ensures x86
     (\s. ht_at_entry pc stack ra (FST layout) k args u s /\
          ht_b_directory (FST layout) ds prior rs ptr mark s /\
          ht_known prior old layout us vs s)
     (\s. ht_at_resume pc stack ra (FST layout) args u mark s /\
          (read RAX s = word 0 \/ ht_known (ht_add_graph prior (val(read RAX s)) (ht_stamp k)) old layout us vs s))
     (ht_at_frame layout stack)`;;

let ht_at_ctx = mk_icomb(`FST:A#B->A`,ht_chn_layout);;

let HT_AT_STAMP = prove
 (ht_at_stamp_spec,
  REWRITE_TAC[ht_at_site;ensures;ht_at_entry;ht_b_directory] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o MATCH_MP HT_AT_BOOL) THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;`LENGTH(ht_operators ds)`,`n:num`] (SPEC_ALL HT_AT_OPEN)) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_at_inner;ALL_APPEND;ht_at_top]) THEN ASM_MESON_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AT_PUSH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_base]) THEN
  MP_TAC (SPECL [`k:num`;`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`pc+254`;`ht_at_stack stack`;`word(pc+35):int64`;`i:num`]
    HT_TYSTAMP_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_ts_input] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_AT_TS_BYTES THEN MATCH_MP_TAC HT_AT_CODE THEN
      MAP_EVERY EXISTS_TAC [`ht_at_top stack`;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ht_at_inner;ALL_APPEND]) THEN ASM_MESON_TAC[];
      MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`ht_at_top stack`] THEN
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[ht_chn_answer;REWRITE_RULE[GSYM ht_at_stack] (WORD_RULE
     `word_add (word_sub stack (word 16)) (word 8):int64 = word_sub stack (word 8)`)]) THEN
  MP_TAC(INST [`v:x86state`,`u:x86state`] (SPEC_ALL HT_AT_INNER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_base] o
    check (fun h -> rand(concl h) = `v:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_frame]) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_at_resume] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_AT_CODE THEN MAP_EVERY EXISTS_TAC [`ht_at_inner layout stack`;`s:x86state`];
    MATCH_MP_TAC HT_AT_WORD THEN MAP_EVERY EXISTS_TAC [`ht_at_inner layout stack`;`s:x86state`];
    MATCH_MP_TAC HT_AT_WORD THEN MAP_EVERY EXISTS_TAC [`ht_chn_writes layout (ht_at_stack stack)`;`t:x86state`];
    MATCH_MP_TAC HT_AT_WORD THEN MAP_EVERY EXISTS_TAC [`ht_at_inner layout stack`;`s:x86state`];
    MATCH_MP_TAC HT_AT_SMALL] THEN ASM_REWRITE_TAC[]);;
