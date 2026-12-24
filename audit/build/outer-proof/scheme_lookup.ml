(* The binding table is scanned in order. A miss returns the exact
   address of the unused slot, before any write is attempted. *)
needs "../outer-proof/scheme.ml";;

let HT_POLY_EMPTY = prove
 (`!pc p. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+189) /\
          read R11 s = word 0 /\ read RAX s = p)
     (\s. read RIP s = word(pc+218) /\ read RAX s = p)
     ht_poly_ro`,
  REWRITE_TAC[ht_poly_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_poly_next_spec =
 `!pc p n a i. n < 2 EXP 64 - 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+189) /\
          read RAX s = p /\ read R11 s = word(SUC n) /\ read RSI s = a /\
          read (memory :> bytes64 p) s = i)
     (\s. if word_ushr i 31 = a then read RIP s = word(pc+242) /\ read R9 s = i
          else read RIP s = word(pc+189) /\ read RAX s = word_add p (word 8) /\
               read R11 s = word n)
     ht_poly_ro`;;

let HT_POLY_NEXT = prove
 (ht_poly_next_spec,
  REWRITE_TAC[ht_poly_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(SUC n):int64) = SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1] THEN
  UNDISCH_THEN `val(word(SUC n):int64) = SUC n` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;NOT_SUC])) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC (2--6) THEN
  ht_poly_branch `word_ushr (i:int64) 31 = a` 7 THENL
   [ALL_TAC;X86_STEPS_TAC HT_SCHEME_EXEC (8--10)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let HT_POLY_BOUND = prove
 (`!pc i b. ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+242) /\
          read R9 s = i /\ read RDX s = b)
     (\s. read RIP s = word(pc + (if ht_lo31 i = b then 261 else 291)))
     ht_poly_ro`,
  REWRITE_TAC[ht_poly_ro;ht_lo31;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [1;2] THEN
  ht_poly_branch `word_zx (word_and (word_zx (i:int64):int32) (word 2147483647)):int64 = b` 3 THENL
   [X86_STEPS_TAC HT_SCHEME_EXEC [4];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_poly_pairs = new_recursive_definition list_RECURSION
 `(ht_poly_pairs types m p [] <=> T) /\
  (ht_poly_pairs types m p (CONS (q:type#type) il) <=>
     types (val(word_ushr (read (bytes64 p) m) 31)) (SND q) /\
     types (val(ht_lo31 (read (bytes64 p) m))) (FST q) /\
     ht_poly_pairs types m (word_add p (word 8)) il)`;;

let ht_poly_lookup_spec =
 `!il pc types m p a v.
    ht_codes types /\ types (val a) v /\ ht_poly_pairs types m p il /\
    LENGTH il < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ read RIP s = word(pc+189) /\
          read RAX s = p /\ read R11 s = word(LENGTH il) /\ read RSI s = a /\ read memory s = m)
     (\s. if MEM v (MAP SND il) then
             read RIP s = word(pc+242) /\ types (val(ht_lo31 (read R9 s))) (REV_ASSOCD v il v)
          else read RIP s = word(pc+218) /\ read RAX s = ht_cell p (LENGTH il))
     ht_poly_saved`;;

let HT_POLY_LOOKUP = prove
 (ht_poly_lookup_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_poly_pairs;LENGTH;HT_TM_REV;MEM;MAP] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`] HT_POLY_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_cell;MULT_CLAUSES;WORD_ADD_0] THEN MATCH_MP_TAC HT_POLY_SAVE THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  let i = `read (bytes64 p) (m:int64->byte)` in
  SUBGOAL_THEN `LENGTH(t:(type#type)list) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(fun h ->
    HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`p:int64`;`LENGTH(t:(type#type)list)`;
      `a:int64`;i] HT_POLY_NEXT) h)) THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  SUBGOAL_THEN `word_ushr (read (bytes64 p) (m:int64->byte)) 31 = a <=> v = SND (h:type#type)`
    (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC HT_TM_TYPE_ID THEN EXISTS_TAC `types:num->type->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `v = SND (h:type#type)` THEN
  FIRST_X_ASSUM (fun th -> if is_neg(concl th) then REWRITE_TAC[th;ONCE_REWRITE_RULE[EQ_SYM_EQ] th] else REWRITE_TAC[th]) THEN
  STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_POLY_SAVE) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(t:(type#type)list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPECL [`pc:num`;`types:num->type->bool`;`m:int64->byte`;
      `word_add p (word 8):int64`;`a:int64`;`v:type`] ih)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_scheme_mc` THEN
    UNDISCH_TAC `ht_poly_saved s u` THEN REWRITE_TAC[ht_poly_saved] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ht_cell;ADD1;LEFT_ADD_DISTRIB;MULT_CLAUSES;WORD_ADD;
    WORD_RULE `word_add (word_add p (word 8)) x:int64 = word_add p (word_add (word 8) x)`] THEN
  DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_POLY_SAVE_TRANS THEN EXISTS_TAC `u:x86state` THEN
  ASM_REWRITE_TAC[]);;
