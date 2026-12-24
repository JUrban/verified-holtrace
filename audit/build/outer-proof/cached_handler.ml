(* The complete claim path, including parsing and both failure exits. *)
needs "../outer-proof/cached_finish.ml";;

let ht_pass_place = new_definition
 `ht_pass_place pc stack layout classes code cells ends room limit pool <=>
    ht_t_place pc stack layout classes code cells ends room limit /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_pc_place (pc+6439) (word_sub stack (word 16)) layout pool /\
    ht_pass_safe pc stack layout classes code cells ends room limit
      (ht_pc_writes (word_sub stack (word 16)) pool)`;;

let ht_pc_handler_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending a bs used pool tail.
    ht_pass_place pc stack layout classes code cells ends room limit pool /\
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_precache_mc tail /\ (!k. k < 256 ==> ht_cached_validator tail k) /\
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

let HT_PC_HANDLER = prove
 (ht_pc_handler_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pass_place] THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_precache_mc tail` SUBST_ALL_TAC THEN
  MATCH_MP_TAC HT_T_HANDLER_WITH THEN
  ASM_SIMP_TAC[HT_LINK_SETUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_PC_CONTINUE THEN EXISTS_TAC `tail:byte list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[HT_LINK_ENV] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_t_finished]]);;

let ht_pc_areas = new_definition
 `ht_pc_areas stack ctx cells ends room limit pool =
    APPEND (ht_proof_regions ctx cells ends room limit)
           (ht_pc_writes (word_sub stack (word 16)) pool)`;;

let HT_PC_ROOM = prove
 (`!stack ctx cells ends room limit pool a bs.
    ht_room_for ctx (ht_pc_areas stack ctx cells ends room limit pool) a bs <=>
    ht_room_for ctx (ht_proof_regions ctx cells ends room limit) a bs /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_pc_writes (word_sub stack (word 16)) pool)`,
  REWRITE_TAC[ht_pc_areas;ht_room_for;ALL;ALL_APPEND;CONJ_ASSOC]);;

let ht_pc_close_spec =
 `!pc stack layout classes code cells ends room limit keep pool tail.
    ht_pass_place pc (word_sub stack (word 8)) layout classes code cells ends room limit pool /\
    (!u v. ht_protected (ht_t_writes (word_sub stack (word 8)) (FST layout) cells ends room limit)
           u v ==> keep u ==> keep v) /\
    (!u v. ht_protected (ht_pc_writes (word_sub (word_sub stack (word 8)) (word 16)) pool)
           u v ==> keep u ==> keep v) /\
    code = APPEND ht_precache_mc tail /\ (!k. k < 256 ==> ht_cached_validator tail k)
    ==> ht_t_contract pc stack (FST layout)
      (ht_link_state pool pc stack layout classes
        (ht_pc_areas (word_sub stack (word 8)) (FST layout) cells ends room limit pool)
        cells ends room limit code keep) keep`;;

let HT_PC_CLOSE = prove
 (ht_pc_close_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_precache_mc tail` SUBST_ALL_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_pass_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_pass_place`)) THEN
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
  let places = [`pc:num`;sp0;layout;`classes:int64`;`APPEND ht_precache_mc tail`;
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
      mk_var("pool",type_of ht_projection_tm);`tail:byte list`]) HT_PC_HANDLER) THEN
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
