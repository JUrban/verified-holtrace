(* The extended preparation pass and read-only validator have the
   original driver interface at the claim-handler boundary. *)
needs "../outer-proof/ready.ml";;
needs "../outer-proof/permitted_publish.ml";;
needs "../outer-proof/cached_handler.ml";;

let ht_ready_continue_spec =
 `!pc stack layout classes tail code cells ends room limit pool keep q rest tys tms db ns pending xs.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_ready_place (pc+6439) (word_sub stack (word 16)) layout pool cells ends room limit /\
    ht_pass_safe pc stack layout classes code cells ends room limit
       (ht_pc_writes (word_sub stack (word 16)) pool) /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail /\ (!k. k < 256 ==> ht_permitted_validator tail k)
    ==> ht_t_continue pc stack layout classes code cells ends room limit
          (ht_link_keep pool layout tys tms keep) q rest tys tms db ns pending xs
          (\t. ht_t_finished pc stack layout classes code cells ends room limit keep q rest
                 tys tms db ns pending xs t /\
               (read RAX t = word 0 \/ ht_linked pool layout tys tms t))`;;

let HT_READY_CONTINUE = prove
 (ht_ready_continue_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_t_continue;hoare;HT_LINK_ENV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env;ASSUME `code = APPEND ht_ready_mc tail`;
       bytes_loaded_append;HT_READY_LENGTH] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env`)) THEN
  MP_TAC(SPECL [`pc+6439`;`word_sub stack (word 16):int64`;mk_var("layout",type_of ht_layout_tm);
     mk_var("pool",type_of ht_projection_tm);`tys:type list`;`tms:term list`;
     `word((pc+5422)+159):int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
     `db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`;`h:term list`;`p:term`] HT_READY_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5422)+1017=pc+6439`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "projected") STRIP_ASSUME_TAC) THEN
  let pool = mk_var("pool",type_of ht_projection_tm) in
  let writes = mk_icomb(mk_icomb(`ht_pc_writes`,`word_sub stack (word 16):int64`),pool) in
  MP_TAC(SPECL (ht_t_places @ ht_t_payload @
       [`h:term list`;`p:term`;`s:x86state`;`t:x86state`;writes]) HT_PASS_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REMOVE_THEN "projected" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC (SPEC_ALL HT_PASS_REJECT) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
     [ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 =
                                 word_sub s (word 8)`];
      GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env;ASSUME `code = APPEND ht_ready_mc tail`;
       bytes_loaded_append;HT_READY_LENGTH] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env` && rand(concl th) = `t:x86state`)) THEN
  let linked = list_mk_comb(`ht_link_keep`,[mk_var("pool",type_of ht_projection_tm);
    mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;`keep:x86state->bool`]) in
  MP_TAC (INST [linked,`keep:x86state->bool`] (SPEC_ALL HT_PERMITTED_VALIDATE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE
       (MATCH_MP_TAC HT_LINK_SETUP THEN ASM_REWRITE_TAC[]));DISCH_THEN HT_CALL_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD;ARITH_RULE `(pc+6439)+1031 = (pc+5422)+2048`]) THEN
    ASM_REWRITE_TAC[HT_LINK_ENV;ARITH_RULE `(pc+6439)+1031 = (pc+5422)+2048`];
    GEN_TAC THEN REWRITE_TAC[ht_t_finished;HT_LINK_ENV] THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let ht_ready_handler_place = new_definition
 `ht_ready_handler_place pc stack layout classes code cells ends room limit pool <=>
    ht_t_place pc stack layout classes code cells ends room limit /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_ready_place (pc+6439) (word_sub stack (word 16)) layout pool cells ends room limit /\
    ht_pass_safe pc stack layout classes code cells ends room limit
      (ht_pc_writes (word_sub stack (word 16)) pool)`;;

let ht_ready_handler_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending a bs used pool tail.
    ht_ready_handler_place pc stack layout classes code cells ends room limit pool /\
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail /\ (!k. k < 256 ==> ht_permitted_validator tail k) /\
    ht_t_span stack layout cells ends room limit a bs /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH db <= limit /\ used <= room
    ==> hoare x86
     (\s. read RIP s = word(pc+5422) /\ read RSP s = stack /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs /\
          ht_t_env pc stack layout classes code cells ends room limit
            (ht_link_keep pool layout tys tms keep) q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\ ht_archive cells ends used tms db s)
     (\t. ht_t_finished pc stack layout classes code cells ends room limit keep q rest
            tys tms db ns pending (MAP val bs) t /\
          (read RAX t = word 0 \/ ht_linked pool layout tys tms t))`;;

let HT_READY_HANDLER = prove
 (ht_ready_handler_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ready_handler_place] THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_ready_mc tail` SUBST_ALL_TAC THEN
  MATCH_MP_TAC HT_T_HANDLER_WITH THEN
  ASM_SIMP_TAC[HT_LINK_SETUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_READY_CONTINUE THEN EXISTS_TAC `tail:byte list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[HT_LINK_ENV] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_t_finished]]);;

let ht_ready_close_spec =
 `!pc stack layout classes code cells ends room limit keep pool tail.
    ht_ready_handler_place pc (word_sub stack (word 8)) layout classes code cells ends room limit pool /\
    (!u v. ht_protected (ht_t_writes (word_sub stack (word 8)) (FST layout) cells ends room limit)
           u v ==> keep u ==> keep v) /\
    (!u v. ht_protected (ht_pc_writes (word_sub (word_sub stack (word 8)) (word 16)) pool)
           u v ==> keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail /\ (!k. k < 256 ==> ht_permitted_validator tail k)
    ==> ht_t_contract pc stack (FST layout)
      (ht_link_state pool pc stack layout classes
        (ht_pc_areas (word_sub stack (word 8)) (FST layout) cells ends room limit pool)
        cells ends room limit code keep) keep`;;

let HT_READY_CLOSE = prove
 (ht_ready_close_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_ready_mc tail` SUBST_ALL_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ready_handler_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ready_handler_place`)) THEN
  REWRITE_TAC[ht_t_contract;FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`bs:byte list`;`a:int64`;`c:byte`;
    `xs:byte list`;`rest:byte list`] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_call])
    (CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[HT_LINK_STATE;FST;SND;ht_check_state;ht_ready;ht_queue_aux;
                                    ht_proof_aux;ht_proof_store]))) THEN
  let sp0 = `word_sub stack (word 8):int64` in
  let q = `word_add a (word(2 + LENGTH (xs:byte list))):int64` in
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let places = [`pc:num`;sp0;layout;`classes:int64`;`APPEND ht_ready_mc tail`;
                `cells:int64`;`ends:int64`;`room:num`;`limit:num`] in
  let payload = [`keep:x86state->bool`;q] @ tl(tl ht_t_payload) in
  let cancel = WORD_RULE `word_add (word_sub stack (word 8)) (word 8):int64 = stack` in
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_PC_ROOM] (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_PC_ROOM] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_room_for` && vfree_in `bs:byte list` (concl th))) THEN
  MP_TAC (SPECL [sp0;layout;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`a:int64`;
    `bs:byte list`;`c:byte`;`xs:byte list`;`rest:byte list`] HT_T_SPANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_t_span;cancel];STRIP_TAC] THEN
  MP_TAC (SPECL (places @ payload @ [`word_add a (word 1):int64`;`xs:byte list`;`used:num`;
      mk_var("pool",type_of ht_projection_tm);`tail:byte list`]) HT_READY_HANDLER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_t_setup];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[HT_LINK_ENV;ht_link_keep;ht_t_env] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[ht_t_finished;ht_t_env;cancel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "result")))) (LABEL_TAC "linked")) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_static` && rand(concl th) = `t:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tail_span] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_tail_span` && rand(concl th) = `t:x86state`)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "linked" (DISJ_CASES_THEN ASSUME_TAC) THENL
   [UNDISCH_TAC `read RAX t = word 0` THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `tys:type list,tms:term list,CONS (h,p) (db:(term list#term)list),
                             ns:(num list)list,NONE:ht_rule option` THEN
  UNDISCH_TAC (vsubst [sp0,`sp0:int64`;q,`q:int64`]
       `ht_t_span sp0 layout cells ends room limit q rest`) THEN
  REWRITE_TAC[ht_t_span;cancel] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HT_LINK_STATE;HT_PC_ROOM;FST;SND;ht_check_state;ht_ready;ht_queue_aux;ht_proof_aux] THEN
  EXISTS_TAC `[]:(num#num)list` THEN ASM_REWRITE_TAC[]);;
