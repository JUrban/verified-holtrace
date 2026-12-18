(* The byte loop sees two consecutive name rows per subset. Either
   result must be an actual type scheme for the exact input name. *)
needs "../../proof/bijlookup_code.ml";;

let ht_bl_ok = new_definition
 `ht_bl_ok prior ds xs id <=>
    ?name ty. ht_symbol (MAP val (xs:byte list)) = SOME name /\
         MEM (name,ty) (ht_symbols ds) /\ prior (val(id:int64)) ty`;;

let ht_bl_row_spec =
 `!rs prior ds pc p n a xs. SUC n < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlookup_mc /\ read RIP s = word pc /\
          read RCX s = word(SUC n) /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read RDI s = a /\ ht_input s a xs /\ ht_bl_row rs prior ds p s)
     (\s. read RIP s = word(pc+38) \/
          read RIP s = word(pc+47) /\
          ht_bl_ok prior ds xs (read (memory :> bytes64 (word_add p (word 24))) s))
     ht_tlu_saved`;;

let HT_BL_ROW = prove
 (ht_bl_row_spec,
  REWRITE_TAC[ensures;ht_bl_row;ht_bij_text] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let addr = `read (memory :> bytes64 p) s` in
  MP_TAC(SPECL [`pc:num`;`p:int64`;`n:num`;`LENGTH(xs:byte list)`;`LENGTH(bs:byte list)`;addr]
     HT_BL_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_tlu_saved_keep o MATCH_MP HT_TLU_HEAD_KEEP)) THEN
  STRIP_TAC THENL [ht_tlu_pass;ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`xs:byte list`;`bs:byte list`;`pc:num`;`a:int64`;addr]
     HT_BL_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(bs:byte list) = LENGTH(xs:byte list)`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  UNDISCH_THEN `LENGTH(bs:byte list) = LENGTH(xs:byte list)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[ht_tlu_saved;ht_tlu_base] THEN DISJ2_TAC THEN
  REWRITE_TAC[ht_bl_ok] THEN MAP_EVERY EXISTS_TAC [`name:string`;`ty:type`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let ht_bl_loop_spec =
 `!n rs prior ds pc p a xs stack ra. n < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlookup_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RCX s = word n /\ read RDX s = p /\ read RSI s = word(LENGTH xs) /\
          read RDI s = a /\ ht_input s a xs /\ ht_bl_table rs prior ds p n s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_bl_ok prior ds xs (read RAX s)))
     ht_tlu_base`;;

let HT_BL_LOOP = prove
 (ht_bl_loop_spec,
  INDUCT_TAC THENL
   [REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC(SPEC_ALL HT_BL_BAD) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_TLU_RET_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (LABEL_TAC "loop") THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_bl_table] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_BL_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_saved_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_BL_LATER) THENL [ht_tlu_memory_tac;ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 ht_tlu_keep ASSUME_TAC o MATCH_MP HT_TLU_STEP_KEEP)) THEN
    REMOVE_THEN "loop" (MP_TAC o SPECL [`rs:(int64#num)list`;`prior:num->type->bool`;`ds:ht_entry list`;
      `pc:num`;`word_add p (word 32):int64`;`a:int64`;`xs:byte list`;`stack:int64`;`ra:int64`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
     [ht_tlu_memory_tac THEN MATCH_MP_TAC HT_BL_STABLE THEN
      EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ht_tlu_keep) THEN
    ht_tlu_pass;ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;
    `read (memory :> bytes64 (word_add p (word 24))) t`] HT_BL_FOUND) THENL
   [ht_tlu_memory_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tlu_keep o MATCH_MP HT_TLU_RET_KEEP)) THEN ht_tlu_pass);;

let HT_BIJLOOKUP_MACHINE = prove
 (`!rs prior ds tms pc p a xs stack ra.
    2 * LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlookup_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RCX s = word(2 * LENGTH(FILTER ht_subset_entry ds)) /\ read RDX s = p /\
          read RSI s = word(LENGTH xs) /\ read RDI s = a /\ ht_input s a xs /\
          ht_bij_store rs prior tms p (FILTER ht_subset_entry ds) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_bl_ok prior ds xs (read RAX s)))
     ht_tlu_base`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  let loop = INST [`2 * LENGTH(FILTER ht_subset_entry ds)`,`n:num`] (SPEC_ALL HT_BL_LOOP) in
  EXISTS_TAC (rand(rator(rator(rand(concl loop))))) THEN CONJ_TAC THENL
   [BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BL_TABLE THEN
    EXISTS_TAC `tms:term list` THEN ASM_REWRITE_TAC[];MATCH_MP_TAC loop THEN ASM_REWRITE_TAC[]]);;
