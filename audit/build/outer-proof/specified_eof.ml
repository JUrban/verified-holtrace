(* The ordinary driver still enters the claim handler with opcode zero.
   Only the target slot at offset 6691 has changed. *)
needs "../outer-proof/specified_claims.ml";;

let ht_sg_site = new_definition
 `ht_sg_site pc stack layout ptr ws goal keep <=>
    let sp = word_sub stack (word 8) in
    let scratch = (ht_visit_area sp,3145728) in
    ht_sg_place (pc+6691) sp layout ptr ws /\
    MAP val ws = ht_expected_term goal /\
    nonoverlapping (word pc,LENGTH ht_drive_mc) scratch /\
    (!s. bytes_loaded s (word(pc+6622)) ht_target_mc ==>
         bytes_loaded s (word(pc+6691)) ht_expect_mc) /\
    (!s. keep s ==> ht_sg_goal (FST layout) ptr ws s) /\
    (!s t. ht_protected [scratch] s t ==> keep s ==> keep t)`;;

let ht_sg_eof_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep ptr ws goal.
    ht_sg_site pc stack layout ptr ws goal keep ==>
    !st a. hoare x86
     (\s. ht_i_call a [] 0 pc stack (FST layout) 77 s /\
          ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep a [] st s)
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
          read RSP s = stack /\ keep s /\
          ht_drive_verdict ([],goal) (ht_finish_state st) (read RAX s))`;;

let HT_SG_EOF = prove
 (ht_sg_eof_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_site;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare;ht_i_state;ht_ready;ht_queue_aux;ht_link_aux;ht_i_aux;ht_proof_aux;
              ARITH_RULE `(pc+568)+5422=pc+5990`;ARITH_RULE `(pc+568)+6054=pc+6622`;ht_i_call] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`a:int64`;`s:x86state`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_stash] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_stash`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_sg_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_sg_place`)) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP HT_GOAL_VIEW (CONJ th h)))) THEN
  let ctx = ht_t_ctx in
  MP_TAC(SPECL [`pc+5990`;`word_sub stack (word 8):int64`;ctx;`word(pc+77):int64`;
    `s:x86state`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;
    vsubst [ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s`;
    `ptr:int64`;`ws:int16 list`;`goal:term`] HT_SG_CLAIMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[ht_at_end;ARITH_RULE `(pc+5990)+632 = pc+6622`;
       ARITH_RULE `(pc+6622)+69 = pc+6691`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_SG_VIEW THEN EXISTS_TAC `tys:type list` THEN ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`cells:int64`;`ends:int64`;`room:num`;`limit:num`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE
    `word_add (word_sub (s:int64) (word 8)) (word 8) = s`] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(ht_visit_area (word_sub stack (word 8)),3145728)]`;`s:x86state`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_static]) THEN ASM_REWRITE_TAC[ALL;ht_input;GSYM bytes_loaded];
    FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP th h))) THEN
    ASM_REWRITE_TAC[]]);;
