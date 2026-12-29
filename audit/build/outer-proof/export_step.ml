(* The name branch touches the label store and its own scratch space.
   In particular the entire pending inference survives a slash record. *)
needs "../outer-proof/export_span.ml";;

let ht_ev_slash_place = new_definition
 `ht_ev_slash_place pc stack layout classes pool base cap cells ends room limit code lb lc lh ids <=>
    let ctx = FST layout in
    let sp = word_sub stack (word 8) in
    let writes = ht_slash_writes sp ctx lb lc lh ids in
    ht_ev_other pc layout classes pool base cap cells ends room limit code writes /\
    ALL (nonoverlapping (stack,32)) writes /\
    ALL (nonoverlapping (word(pc+14603),LENGTH ht_exportgate_mc)) writes /\
    ALL (nonoverlapping (word(pc+14613),LENGTH ht_slash_mc)) writes /\
    ht_label_space ctx lb lc lh ids /\
    ALLPAIRS nonoverlapping [(word(pc+14613),LENGTH ht_slash_mc);(sp,8)]
      [(ctx,352);(ids,8*(lc+1))] /\
    ALLPAIRS nonoverlapping [(word(pc+14613),LENGTH ht_slash_mc);(sp,8);(ctx,352);(ids,8*(lc+1));(classes,512)]
      (ht_slash_area sp lb lc lh) /\
    ALL (nonoverlapping (word_sub sp (word 48),56)) [(lb,16*lc);(lh,8*(2 EXP 28))]`;;

let ht_ev_step_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep lb lc lh ids.
    let ctx = FST layout in
    let writes = ht_slash_writes (word_sub stack (word 8)) ctx lb lc lh ids in
    ht_ev_slash_place pc stack layout classes pool base cap cells ends room limit code lb lc lh ids /\
    (!s t. ht_protected writes s t ==> keep s ==> keep t)
    ==> ht_slash_contract pc stack ctx (ht_with_exports (\ns.
        ht_ev_restrict ctx writes (ht_i_state pool pc stack layout classes areas
          base cap cells ends room limit code (ht_ev_save pc ctx lb lc lh ids keep ns)))) keep`;;


let HT_EV_STEP = prove
 (ht_ev_step_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place") (LABEL_TAC "stable")) THEN
  REWRITE_TAC[ht_slash_contract;ht_with_exports;ht_ev_restrict;hoare;FORALL_PAIR_THM;ht_exports_of] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
                       `ns:(num list)list`;`pending:ht_rule option`;
                       `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "take") ASSUME_TAC))) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "call")
    (CONJUNCTS_THEN2 (LABEL_TAC "room") (LABEL_TAC "ready"))) THEN
  USE_THEN "place" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ev_slash_place;LET_DEF;LET_END_DEF]) THEN
  USE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_i_state;ht_ready;ht_queue_aux;ht_ev_save]) THEN
  USE_THEN "take" (fun tk ->
    FIRST_ASSUM(fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_CURSOR_RECORD (CONJ h tk))) THEN
    USE_THEN "room" (fun r -> STRIP_ASSUME_TAC(MATCH_MP HT_EV_SPANS (CONJ r tk)))) THEN
  FIRST_ASSUM(fun h ->
    let st = REWRITE_RULE[ht_stash] (check (fun th -> fst(strip_comb(concl th)) = `ht_stash`) h) in
    ASSUME_TAC(CONJUNCT1 st) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 st))) THEN
  MP_TAC(SPECL [`xs:byte list`;`word_add a (word 1):int64`;`classes:int64`;
    `LENGTH(db:(term list#term)list)`;`pc+14613`;`word_sub stack (word 8):int64`;ht_t_ctx;
    `word(pc+54):int64`;`ns:(num list)list`;`lb:int64`;`lc:num`;`lh:int64`;`ids:int64`] HT_SLASH) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slash_writes;ALL_APPEND;ALLPAIRS]) THEN
    ASM_REWRITE_TAC[ht_slash_site;ALLPAIRS];ALL_TAC] THEN
  DISCH_THEN HT_CHAIN_TAC THENL
   [USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_slash_call]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_static]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result")))
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs]) (LABEL_TAC "protected"))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_slash_call;ht_tail_span]) THEN
  USE_THEN "stable" (fun h -> USE_THEN "protected" (fun p -> FIRST_ASSUM(fun k ->
    ASSUME_TAC(MATCH_MP (MATCH_MP h p) k)))) THEN
  let ws = vsubst [ht_t_ctx,`ctx:int64`]
    `ht_slash_writes (word_sub stack (word 8)) ctx lb lc lh ids` in
  REWRITE_TAC[ht_drive_resume] THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub stack (word 8)) (word 8):int64 = stack`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_ev_other;ht_i_code_clear;ALLPAIRS]) THEN
    ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN2 (fun z -> REWRITE_TAC[z]) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN EXISTS_TAC `tys:type list,tms:term list,db:(term list#term)list,
    CONS (x:num list) ns,pending:ht_rule option` THEN
  ASM_REWRITE_TAC[ht_exports_of;ht_set_advance;ht_advance;ht_kind;HD;ARITH_EQ;ht_bind] THEN
  MATCH_MP_TAC HT_EV_REJOIN THEN
  MAP_EVERY EXISTS_TAC [vsubst [ht_t_ctx,`ctx:int64`] `ht_ev_save pc ctx lb lc lh ids keep ns`;
    `bs:byte list`;`ns:(num list)list`;`s:x86state`;ws;`c:byte`] THEN
  ASM_REWRITE_TAC[ht_ev_save] THEN CONJ_TAC THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded]);;
