(* The name check inspects every pair of descriptors. It neither
   reads nor relies on the intro or theorem token vectors. *)
needs "../../proof/manifest_outer.ml";;

let ht_mf_unique = new_recursive_definition list_RECURSION
 `(ht_mf_unique [] <=> T) /\
  (ht_mf_unique (CONS xs rest) <=> ht_mf_valid xs /\ ~MEM xs rest /\ ht_mf_unique rest)`;;

let ht_mf_transfer rows p st =
  let h = SPECL [st;`s:x86state`;p;rows] HT_MF_ROWS_KEEP in
  MP_TAC h THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;;

let ht_mf_head_spec =
 `!rows pc p a xs. SUC(LENGTH rows) < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+14) /\ read R8 s = p /\ read R9 s = word(SUC(LENGTH rows)) /\
          ht_mf_rows p (CONS (a,xs) rows) s)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+14) /\
          read R8 s = word_add p (word 48) /\ read R9 s = word(LENGTH rows) /\
          ht_mf_valid xs /\ ~MEM xs (MAP SND rows))
     ht_mf_fixed`;;

let HT_MF_HEAD = prove
 (ht_mf_head_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_mf_rows;FST;SND] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let rows = `rows:(int64#byte list)list`
  and args = [`pc:num`;`p:int64`;`LENGTH(rows:(int64#byte list)list)`;
              `a:int64`;`word(LENGTH(xs:byte list)):int64`] in
  MP_TAC(SPECL args HT_MF_PICK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_mf_preserve o MATCH_MP HT_MF_OPEN_KEEP)) THEN
  MP_TAC(SPECL [`pc:num`;`xs:byte list`;`a:int64`] HT_MF_LABEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (ht_mf_preserve o MATCH_MP HT_MF_PAIR_KEEP)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_mf_pass;ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL args HT_MF_PROGRESS) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_mf_preserve o MATCH_MP HT_MF_OPEN_KEEP)) THEN
  MP_TAC(SPECL [rows;`pc:num`;`word_add p (word 48):int64`;`a:int64`;`xs:byte list`] HT_MF_LATER) THEN
  ANTS_TAC THENL
   [ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_mf_valid] (ASSUME `ht_mf_valid xs`))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ht_mf_transfer rows `word_add p (word 48):int64` `v:x86state`;ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_mf_pass);;

let ht_mf_loop_spec =
 `!rows pc p. LENGTH rows < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+14) /\
          read R8 s = p /\ read R9 s = word(LENGTH rows) /\ ht_mf_rows p rows s)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+114) /\ ht_mf_unique (MAP SND rows))
     ht_mf_fixed`;;

let HT_MF_LOOP = prove
 (ht_mf_loop_spec,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;LENGTH;MAP;SND;ht_mf_unique] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_MF_DONE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_mf_preserve o MATCH_MP HT_MF_OPEN_KEEP)) THEN
    ht_mf_pass;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`;`xs:byte list`;`rows:(int64#byte list)list`] THEN
  DISCH_THEN (LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let rows = `rows:(int64#byte list)list` and q = `word_add p (word 48):int64` in
  MP_TAC(SPECL [rows;`pc:num`;`p:int64`;`a:int64`;`xs:byte list`] HT_MF_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_mf_pass;ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;q]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_mf_rows]) THEN
    FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h)) THEN ht_mf_transfer rows q `t:x86state`;
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_mf_pass]);;

let ht_mf_entry_spec =
 `!pc ctx p pins. LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word pc /\ read RDX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\ ht_pins p pins s)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+114) /\ ht_mf_unique (MAP SND (MAP FST pins)))
     ht_mf_fixed`;;

let HT_MF_ENTRY = prove
 (ht_mf_entry_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let pins = `pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list` in
  let rows = `MAP FST (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`p:int64`;
    `word(LENGTH(pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)):int64`] HT_MF_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_mf_preserve o MATCH_MP HT_MF_OPEN_KEEP)) THEN
  MP_TAC(SPECL [pins;`p:int64`;`s:x86state`] HT_MF_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL [rows;`pc:num`;`p:int64`] HT_MF_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[LENGTH_MAP] THEN ht_mf_transfer rows `p:int64` `t:x86state`;
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_mf_preserve) THEN ht_mf_pass]);;
