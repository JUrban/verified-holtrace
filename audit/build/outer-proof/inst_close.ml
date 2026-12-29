(* The remaining input is disjoint from both scratch ranges. A
   successful claim releases the array even when it held substitution operands. *)
needs "../outer-proof/inst_ready.ml";;

let ht_ic_areas = new_definition
 `ht_ic_areas stack ctx cells ends room limit pool =
    CONS (ht_sc_area (word_sub stack (word 16)) 3145808)
      (ht_pc_areas stack ctx cells ends room limit pool)`;;

let HT_IC_ROOM = prove
 (`!stack ctx cells ends room limit pool base cap a bs.
    ht_room_for ctx (ht_i_areas ctx base cap (ht_ic_areas stack ctx cells ends room limit pool)) a bs <=>
    ht_room_for ctx (ht_proof_regions ctx cells ends room limit) a bs /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_iv_writes (word_sub stack (word 16)) base cap) /\
    nonoverlapping (a,LENGTH bs) (word_add ctx (word 288),24)`,
  REWRITE_TAC[ht_i_areas;ht_ic_areas;ht_iv_writes;ht_pc_areas;ht_room_for;ALL;ALL_APPEND] THEN
  MESON_TAC[]);;

let ht_ic_close_spec =
 `!tail pc stack layout classes code cells ends room limit base cap keep pool.
    ht_ic_shared pc (word_sub stack (word 8)) layout classes code cells ends room limit base cap pool /\
    ht_suite tail (pc+8038) (word_sub (word_sub stack (word 8)) (word 16)) base cap layout pool cells ends room limit /\
    (!u v. ht_protected (ht_t_writes (word_sub stack (word 8)) (FST layout) cells ends room limit)
           u v ==> keep u ==> keep v) /\
    (!u v. ht_protected (ht_pc_writes (word_sub (word_sub stack (word 8)) (word 16)) pool)
           u v ==> keep u ==> keep v) /\
    (!u v. ht_protected (ht_iv_writes (word_sub (word_sub stack (word 8)) (word 16)) base cap)
           u v ==> keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail
    ==> ht_i_t_contract pc stack (FST layout)
      (ht_i_state pool pc stack layout classes
        (ht_ic_areas (word_sub stack (word 8)) (FST layout) cells ends room limit pool)
        base cap cells ends room limit code keep) keep`;;

let HT_IC_CLOSE = prove
 (ht_ic_close_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_ready_mc tail` SUBST_ALL_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ic_shared;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_shared`)) THEN
  REWRITE_TAC[ht_i_t_contract;FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`bs:byte list`;`a:int64`;`c:byte`;
    `xs:byte list`;`rest:byte list`] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  let offsets = [ARITH_RULE `(pc+568)+5422 = pc+5990`;ARITH_RULE `(pc+568)+6054 = pc+6622`;
                 ARITH_RULE `(pc+568)+6439 = pc+7007`] in
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_i_call])
    (CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE(offsets @ [ht_i_state;ht_ready;ht_queue_aux;ht_link_aux;
           ht_i_aux;ht_i_hold;ht_proof_aux;ht_proof_store;FST;SND])))) THEN
  let sp0 = `word_sub stack (word 8):int64` in
  let q = `word_add a (word(2 + LENGTH (xs:byte list))):int64` in
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let places = [`tail:byte list`;`pc:num`;sp0;layout;`classes:int64`;`APPEND ht_ready_mc tail`;
                `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`base:int64`;`cap:num`] in
  let payload = [`keep:x86state->bool`;q] @ tl(tl ht_ic_payload) in
  let cancel = WORD_RULE `word_add (word_sub stack (word 8)) (word 8):int64 = stack` in
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_IC_ROOM] (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_IC_ROOM] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_room_for` && vfree_in `bs:byte list` (concl th))) THEN
  MP_TAC (SPECL [sp0;layout;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`a:int64`;
    `bs:byte list`;`c:byte`;`xs:byte list`;`rest:byte list`] HT_T_SPANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_t_span;cancel];STRIP_TAC] THEN
  MP_TAC (SPECL (places @ payload @ [`word_add a (word 1):int64`;`xs:byte list`;`used:num`;
      mk_var("pool",type_of ht_projection_tm)]) HT_IC_HANDLER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_ic_setup];DISCH_THEN HT_CALL_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_i_pairs] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_i_pairs`)) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_i_pairs] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_i_pairs`)) THEN
    ASM_REWRITE_TAC[HT_IC_SAVED_ENV;ht_ic_env;ht_i_fixed];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ic_done;ht_ic_env;ht_i_fixed;cancel] THEN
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
  ASM_REWRITE_TAC[ht_i_state;ht_ready;ht_queue_aux;HT_IC_ROOM] THEN
  EXISTS_TAC `[]:(num#num)list` THEN
  ASM_REWRITE_TAC(offsets @ [ht_link_aux;FST;SND;ht_i_aux;ht_proof_aux;ht_i_hold;
                              ht_i_pairs;ht_i_pending;option_DISTINCT]));;
