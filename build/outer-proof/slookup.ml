(* The projected source ID determines a first-match search. *)
needs "../outer-proof/smatch.ml";;

let ht_sm_saved = new_definition
 `ht_sm_saved s t <=>
    read R14 t = read R14 s /\ read memory t = read memory s /\
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read R15 t = read R15 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s`;;

let HT_SM_SAVED = prove
 (`!s t. ht_sm_ro s t ==> ht_sm_saved s t`,
  REWRITE_TAC[ht_sm_ro;ht_sm_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SM_COMPOSE = prove
 (`!s t u. ht_sm_saved s t /\ ht_sm_saved t u ==> ht_sm_saved s u`,
  REWRITE_TAC[ht_sm_saved;ht_claim_regs] THEN MESON_TAC[]);;

let HT_SM_INIT = prove
 (`!pc p n a b. ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+180) /\
          read RDX s = p /\ read RCX s = n /\ read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = word(pc+186) /\ read RAX s = p /\ read R11 s = n /\
          read R9 s = a /\ read R10 s = b)
     ht_sm_ro`,
  REWRITE_TAC[ht_sm_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SMATCH_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SM_EMPTY = prove
 (`!pc a b. ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+186) /\
          read R11 s = word 0 /\ read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = word(pc+209) /\ read R9 s = a /\ read R10 s = b)
     ht_sm_ro`,
  REWRITE_TAC[ht_sm_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SMATCH_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_sm_next_spec =
 `!pc p n a b i j. n < 2 EXP 64 - 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+186) /\
          read RAX s = p /\ read R11 s = word(SUC n) /\ read R9 s = a /\ read R10 s = b /\
          read (memory :> bytes64 p) s = i /\ read (memory :> bytes64 (word_add p (word 8))) s = j)
     (\s. read R10 s = b /\
          (if a = i then read RIP s = word(pc+209) /\ read R9 s = j
           else read RIP s = word(pc+186) /\ read R9 s = a /\ read RAX s = word_add p (word 16) /\
                read R11 s = word n))
     ht_sm_ro`;;

let HT_SM_NEXT = prove
 (ht_sm_next_spec,
  REWRITE_TAC[ht_sm_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(SUC n):int64) = SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SMATCH_EXEC [1] THEN
  UNDISCH_THEN `val(word(SUC n):int64) = SUC n` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;NOT_SUC])) THEN X86_STEPS_TAC HT_SMATCH_EXEC [2;3] THEN
  ht_sm_branch `a:int64 = i` 4 THENL
   [X86_STEPS_TAC HT_SMATCH_EXEC [5];X86_STEPS_TAC HT_SMATCH_EXEC [5;6;7]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let HT_SM_SAME = prove
 (`!pc a b. ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+209) /\
          read R9 s = a /\ read R10 s = b)
     (\s. if b = a then read RIP s = word(pc+214) else read RIP s = word(pc+245))
     ht_sm_ro`,
  REWRITE_TAC[ht_sm_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SMATCH_EXEC [1] THEN ht_sm_branch `b:int64 = a` 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_sm_pairs = new_recursive_definition list_RECURSION
 `(ht_sm_pairs nodes m p [] <=> T) /\
  (ht_sm_pairs nodes m p (CONS (q:term#term) il) <=>
     nodes (val(read (bytes64 p) m)) (HLeaf(HFree(SND q))) /\
     nodes (val(read (bytes64 (word_add p (word 8))) m)) (ht_localize (FST q) []) /\
     ht_sm_pairs nodes m (word_add p (word 16)) il)`;;

let HT_SM_FREE_ID = prove
 (`!nodes i j x y. ht_codes nodes /\
       nodes (val(i:int64)) (HLeaf(HFree x)) /\ nodes (val(j:int64)) (HLeaf(HFree y))
       ==> (i = j <=> y = x)`,
  REWRITE_TAC[ht_codes;GSYM VAL_EQ] THEN MESON_TAC[ht_local_INJ;ht_local_ref_INJ]);;

let ht_sm_lookup_spec =
 `!il pc nodes m p a b v.
    ht_codes nodes /\ nodes (val a) (HLeaf(HFree v)) /\ ht_sm_pairs nodes m p il /\
    LENGTH il < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+186) /\
          read RAX s = p /\ read R11 s = word(LENGTH il) /\ read R9 s = a /\
          read R10 s = b /\ read memory s = m)
     (\s. read RIP s = word(pc+209) /\ nodes (val(read R9 s)) (ht_simage il v) /\
          read R10 s = b)
     ht_sm_saved`;;

let HT_SM_LOOKUP = prove
 (ht_sm_lookup_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_sm_pairs;LENGTH;ht_simage] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`] HT_SM_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_SAVED THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  let i = `read (bytes64 p) (m:int64->byte)` in
  let j = `read (bytes64 (word_add p (word 8))) (m:int64->byte)` in
  SUBGOAL_THEN `LENGTH(t:(term#term)list) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(fun h ->
    HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`p:int64`;`LENGTH(t:(term#term)list)`;
      `a:int64`;`b:int64`;i;j] HT_SM_NEXT) h)) THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  SUBGOAL_THEN `a = read (bytes64 p) (m:int64->byte) <=> SND (h:term#term) = v`
    (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC HT_SM_FREE_ID THEN EXISTS_TAC `nodes:num->ht_local->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SM_SAVED) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(t:(term#term)list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPECL [`pc:num`;`nodes:num->ht_local->bool`;`m:int64->byte`;
      `word_add p (word 16):int64`;`a:int64`;`b:int64`;`v:term`] ih)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_smatch_mc` THEN
    UNDISCH_TAC `ht_sm_saved s u` THEN REWRITE_TAC[ht_sm_saved] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_COMPOSE THEN EXISTS_TAC `u:x86state` THEN
  ASM_REWRITE_TAC[]);;
