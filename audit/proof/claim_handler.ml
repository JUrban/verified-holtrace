(* The complete claim handler, including parse failures before validation. *)
needs "../../proof/claim_finish.ml";;

let ht_t_handler_with_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending a bs used out.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_t_continue pc stack layout classes code cells ends room limit keep q rest
      tys tms db ns pending (MAP val bs) out /\
    (!s. read RIP s = word(pc+54) /\ read RSP s = word_add stack (word 8) /\
         read RAX s = word 0 /\
         ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s ==> out s) /\
    ht_t_span stack layout cells ends room limit a bs /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH db <= limit /\ used <= room
    ==> hoare x86
     (\s. read RIP s = word(pc+5422) /\ read RSP s = stack /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\ ht_archive cells ends used tms db s)
      out`;;

let ht_t_payload = [mk_var("keep",`:x86state->bool`);`q:int64`;`rest:byte list`;
   `tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
   `pending:ht_rule option`];;

let HT_T_HANDLER_WITH = prove
 (ht_t_handler_with_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_t_open_tac THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_TERM_COUNT (CONJ th h)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_buffers] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_claim_buffers`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_static`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  let n = `LENGTH (db:(term list#term)list)` in
  let pend = vsubst [ht_t_ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s` in
  MP_TAC (SPECL [`bs:byte list`;`a:int64`;`classes:int64`;`tms:term list`;
    `cells:int64`;`ends:int64`;`used:num`;`room:num`;n;`limit:num`;pend;`pc+5422`;
    `stack:int64`;ht_t_ctx] HT_CLAIM_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (SPEC_ALL HT_T_PARSE_SPACE) THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "parse")))
    STRIP_ASSUME_TAC) THEN
  MP_TAC (SPEC_ALL HT_T_FRAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_PARSE THEN EXISTS_TAC `used:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REMOVE_THEN "parse" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc+5422`;`stack:int64`;`word(pc+54):int64`] HT_CLAIMS_REJECT) THENL
     [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_t_env` && rand(concl th) = `t:x86state`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_ASSUME_REJECT_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_FRAME THEN
      EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]];
    ALL_TAC] THEN
  MP_TAC (SPECL (ht_t_places @ [`LENGTH (db:(term list#term)list)`;`used:num`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC (SPECL (ht_t_places @ ht_t_payload @
          [`MAP val (bs:byte list)`;`ids:num list`;`h:term list`;`p:term`;`used:num`;`out:x86state->bool`]) HT_T_STAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_STASH_MEMORY THEN MAP_EVERY EXISTS_TAC
      [`ht_parse_writes stack (word_add cells (word(8*used))) (room-used)`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPEC_ALL HT_PARSE_ARCHIVE) THEN ASM_REWRITE_TAC[]]);;

let ht_t_handler_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending a bs used.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    (!k. k < 256 ==> ht_validator code k) /\
    ht_t_span stack layout cells ends room limit a bs /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH db <= limit /\ used <= room
    ==> hoare x86
     (\s. read RIP s = word(pc+5422) /\ read RSP s = stack /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\ ht_archive cells ends used tms db s)
      (ht_t_finished pc stack layout classes code cells ends room limit keep q rest
         tys tms db ns pending (MAP val bs))`;;

let HT_T_HANDLER = prove
 (ht_t_handler_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_T_HANDLER_WITH THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_t_continue] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_T_VALIDATE THEN EXISTS_TAC `ids:num list` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_t_finished]]);;

let ht_t_close_spec =
 `!pc stack layout classes code cells ends room limit keep.
    ht_t_place pc (word_sub stack (word 8)) layout classes code cells ends room limit /\
    (!u v. ht_protected (ht_t_writes (word_sub stack (word 8)) (FST layout) cells ends room limit)
           u v ==> keep u ==> keep v) /\
    (!k. k < 256 ==> ht_validator code k) ==>
    ht_t_contract pc stack (FST layout)
      (ht_check_state pc stack layout classes (ht_proof_regions (FST layout) cells ends room limit)
        cells ends room limit code keep) keep`;;

let HT_T_CLOSE = prove
 (ht_t_close_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_t_contract;FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`bs:byte list`;`a:int64`;`c:byte`;
    `xs:byte list`;`rest:byte list`] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_call])
    (CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_check_state;ht_ready;ht_queue_aux;
                                    ht_proof_aux;ht_proof_store]))) THEN
  let sp0 = `word_sub stack (word 8):int64` in
  let q = `word_add a (word(2 + LENGTH (xs:byte list))):int64` in
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let places = [`pc:num`;sp0] @ tl(tl ht_t_places) in
  let payload = [`keep:x86state->bool`;q] @ tl(tl ht_t_payload) in
  let cancel = WORD_RULE `word_add (word_sub stack (word 8)) (word 8):int64 = stack` in
  MP_TAC (SPECL [sp0;layout;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`a:int64`;
    `bs:byte list`;`c:byte`;`xs:byte list`;`rest:byte list`] HT_T_SPANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_t_span;cancel];STRIP_TAC] THEN
  MP_TAC (SPECL (places @ payload @ [`word_add a (word 1):int64`;`xs:byte list`;`used:num`])
    HT_T_HANDLER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_t_setup];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[ht_t_env] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[ht_t_finished;ht_t_env;cancel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "result")))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_static` && rand(concl th) = `t:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tail_span] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_tail_span` && rand(concl th) = `t:x86state`)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `tys:type list,tms:term list,CONS (h,p) (db:(term list#term)list),
                             ns:(num list)list,NONE:ht_rule option` THEN
  UNDISCH_TAC (vsubst [sp0,`sp0:int64`;q,`q:int64`]
       `ht_t_span sp0 layout cells ends room limit q rest`) THEN
  REWRITE_TAC[ht_t_span;cancel] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_check_state;ht_ready;ht_queue_aux;ht_proof_aux] THEN
  EXISTS_TAC `[]:(num#num)list` THEN ASM_REWRITE_TAC[]);;

let ht_validators_sound_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit code.
    ht_queue_boot a bs layout pc stack classes (ht_proof_regions (FST layout) cells ends room limit) /\
    ht_proof_place layout pc stack cells ends room limit code /\
    ht_t_place pc (word_sub (word_sub stack (word 24)) (word 8)) layout classes code
      cells ends room limit /\
    (!k. k < 256 ==> ht_validator code k)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_claims_blank (FST layout) pc cells ends room limit code s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_VALIDATORS_SOUND = prove
 (ht_validators_sound_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (SPEC_ALL HT_EIGHT_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_CLOSE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (SPEC_ALL HT_T_SAVED) THEN ASM_REWRITE_TAC[]);;

let HT_UNARY_SOUND =
  let th = SPEC_ALL HT_VALIDATORS_SOUND in
  GEN_ALL(REWRITE_RULE[HT_UNARY_VALIDATOR]
    (INST [`ht_unary_validator_mc`,`code:byte list`] th));;
