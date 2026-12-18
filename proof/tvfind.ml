(* The graph fixes both the loop bound and the meaning of every key,
   including IDs with no slot in the input type array. *)
needs "../../proof/tvfind_code.ml";;

let HT_TF_TAG = prove
 (`!names types w ty. ht_tykey names types w ty /\ bit 62 w ==>
     ?v. ty = Tyvar v /\ names (val(ht_hi31 w)) v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_TM_TYFIELDS) MP_TAC) THEN
  REWRITE_TAC[GSYM (REWRITE_RULE[BIT_LSB;ADD_CLAUSES]
    (ISPECL [`w:int64`;`62`;`0`] BIT_WORD_USHR))] THEN
  STRUCT_CASES_TAC (ISPEC `ty:type` (cases "type")) THEN
  REWRITE_TAC[ht_tyshape;type_INJ;type_DISTINCT] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[ARITH_RULE `~ODD 0 /\ ~ODD 2`]);;

let HT_TF_SUFFIX = prove
 (`!names ns i v. ht_graph ht_namekey names ns /\ names i v ==> ht_suffix names i v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_graph]) THEN
  FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `(names:num->string->bool) i v`)) THEN
  REWRITE_TAC[ht_namekey] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_suffix;NOT_SUC;NOT_CONS_NIL]);;

let ht_tf_keys = new_definition
 `ht_tf_keys nb tb names types ks s <=>
    (?ns. ht_graph ht_namekey names ns) /\ ht_dh_names nb names s /\
    ht_graph (ht_tykey names) types ks /\ ht_key_reads ks tb s /\ LENGTH ks < 2 EXP 31`;;

let HT_TF_KEY = prove
 (`!nb tb names types ks s j.
    ht_tf_keys nb tb names types ks s /\ j < LENGTH ks ==>
    ?w. read (memory :> bytes64 (word_add tb (word(16*j)))) s = w /\
        (bit 62 w ==> ?v. types (SUC j) (Tyvar v) /\ ht_suffix names (val(ht_hi31 w)) v)`,
  REWRITE_TAC[ht_tf_keys] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `w:int64` ASSUME_TAC o MATCH_MP HT_RECORD_EXISTS) THEN
  EXISTS_TAC `w:int64` THEN CONJ_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [ht_key_reads]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPECL [`j:num`;`w:int64`] o el 2 o CONJUNCTS o REWRITE_RULE[ht_graph]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:type` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`w:int64`;`ty:type`] HT_TF_TAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:string` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:string` THEN CONJ_TAC THENL [ASM_MESON_TAC[];MATCH_MP_TAC HT_TF_SUFFIX THEN
    EXISTS_TAC `ns:int64 list` THEN ASM_REWRITE_TAC[]]);;

let ht_tf_at = new_definition
 `ht_tf_at pc nb tb names types ks a xs j n s <=>
    bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+2) /\
    read RDI s = nb /\ read RSI s = word_add tb (word(16*j)) /\ read RDX s = word n /\
    read RCX s = a /\ read R8 s = word(LENGTH xs) /\ read RAX s = word j /\
    ht_input s a xs /\ ht_tf_keys nb tb names types ks s`;;

let ht_tf_ok = new_definition
 `ht_tf_ok pc types v s <=>
    read RIP s = word(pc+91) /\ (read RAX s = word 0 \/ types (val(read RAX s)) (Tyvar v))`;;

let ht_tf_try_spec =
 `!pc nb tb names types ks a xs v j n.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text v /\ j + SUC n = LENGTH ks ==>
    ensures x86
     (ht_tf_at pc nb tb names types ks a xs j (SUC n))
     (\s. read RAX s = word(SUC j) /\ (read RIP s = word(pc+80) \/ ht_tf_ok pc types v s))
     ht_tf_saved`;;

let ht_tf_mem = ht_tf_keys::ht_dh_names::ht_key_reads::ht_mf_mem;;

let HT_TF_TRY = prove
 (ht_tf_try_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tf_at] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_TF_KEY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_keys]) THEN
  SUBGOAL_THEN `SUC n < 2 EXP 64 /\ val(word(SUC j):int64) = SUC j` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`word_add tb (word(16*j)):int64`;`a:int64`;`LENGTH(xs:byte list)`;
     `w:int64`;`j:num`;`n:num`] HT_TF_FETCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    (ht_tf_preserve o MATCH_MP HT_TF_FETCH_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_tf_pass] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (X_CHOOSE_THEN `y:string` STRIP_ASSUME_TAC o MATCH_MP h)) THEN
  MP_TAC(SPECL [`xs:byte list`;`pc:num`;`nb:int64`;`names:num->string->bool`;
      `a:int64`;`ht_hi31 w`;`y:string`] HT_TF_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_tf_mem) THEN ASM_REWRITE_TAC ht_tf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC) ht_tf_preserve) THEN
  ht_tf_pass THEN REWRITE_TAC[ht_tf_ok] THEN
  SUBGOAL_THEN `v:string = y` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[HT_TEXT];ASM_REWRITE_TAC[]]);;

let ht_tf_more_spec =
 `!pc nb tb names types ks a xs v j n.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text v /\ j + SUC n = LENGTH ks ==>
    ensures x86
     (ht_tf_at pc nb tb names types ks a xs j (SUC n))
     (\s. ht_tf_ok pc types v s \/ ht_tf_at pc nb tb names types ks a xs (SUC j) n s)
     ht_tf_base`;;

let HT_TF_MORE = prove
 (ht_tf_more_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL HT_TF_TRY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ht_tf_preserve) THENL
   [ALL_TAC;ht_tf_pass] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_at]) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`word_add tb (word(16*j)):int64`;`n:num`] HT_TF_NEXT) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_tf_mem) THEN ASM_REWRITE_TAC ht_tf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tf_preserve o MATCH_MP HT_TF_NEXT_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC ht_tf_frames THEN DISJ2_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_tf_mem) THEN ASM_REWRITE_TAC (ht_tf_at::ht_tf_mem) THEN
  REWRITE_TAC[ARITH_RULE `16*SUC j = 16*j+16`;WORD_ADD;WORD_ADD_ASSOC]);;

let ht_tf_loop_spec =
 `!n pc nb tb names types ks a xs v j.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text v /\ j + n = LENGTH ks ==>
    ensures x86
     (ht_tf_at pc nb tb names types ks a xs j n)
     (ht_tf_ok pc types v) ht_tf_base`;;

let HT_TF_LOOP = prove
 (ht_tf_loop_spec,
  INDUCT_TAC THENL [ALL_TAC;FIRST_X_ASSUM (LABEL_TAC "prev")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_at]) THEN
    HT_CHAIN_TAC(SPEC `pc:num` HT_TF_EMPTY) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ht_tf_preserve o MATCH_MP HT_TF_FETCH_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tf_ok;ht_tf_base;ht_chn_regs];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_TF_MORE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) ht_tf_preserve) THENL
   [ht_tf_pass;ALL_TAC] THEN
  REMOVE_THEN "prev" (MP_TAC o SPECL [`pc:num`;`nb:int64`;`tb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`ks:int64 list`;`a:int64`;`xs:byte list`;`v:string`;`SUC j`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_tf_preserve) THEN ht_tf_pass);;

let ht_tvfind_spec =
 `!pc stack ra nb tb names types ks a xs v.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text v ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = nb /\ read RSI s = tb /\ read RDX s = word(LENGTH ks) /\
          read RCX s = a /\ read R8 s = word(LENGTH xs) /\
          ht_input s a xs /\ ht_tf_keys nb tb names types ks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ types (val(read RAX s)) (Tyvar v)))
     (\s t. read memory t = read memory s /\ ht_chn_regs s t)`;;

let HT_TVFIND_MACHINE = prove
 (ht_tvfind_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC(SPEC `pc:num` HT_TF_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tf_preserve o MATCH_MP HT_TF_FETCH_KEEP)) THEN
  MP_TAC(SPECL [`LENGTH(ks:int64 list)`;`pc:num`;`nb:int64`;`tb:int64`;`names:num->string->bool`;
    `types:num->type->bool`;`ks:int64 list`;`a:int64`;`xs:byte list`;`v:string`;`0`] HT_TF_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_tf_mem) THEN
    ASM_REWRITE_TAC (ht_tf_at::WORD_ADD_0::MULT_CLAUSES::ht_tf_mem);ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ht_tf_ok] th))) ht_tf_preserve) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read RAX u`] HT_TF_RETURN) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_tf_mem) THEN ASM_REWRITE_TAC ht_tf_mem;ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tf_preserve o MATCH_MP HT_TF_RET_KEEP)) THEN ht_tf_pass);;
