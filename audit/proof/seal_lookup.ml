(* The same reverse search checks the binder markers below the current
   task and the list of admissible type variables above the work list. *)
needs "../../proof/seal_stack.ml";;

let ht_seal_table = new_definition
 `ht_seal_table upper w = if upper then word_add w (word 1572864):int64 else w`;;

let ht_seal_search = new_definition
 `ht_seal_search pc upper w n a s <=>
    read RIP s = word(pc + (if upper then 150 else 240)) /\
    read R15 s = w /\ read R11 s = word n /\ read RAX s = a`;;

let ht_seal_scan = new_definition
 `ht_seal_scan = MAYCHANGE [RIP;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SEAL_SCAN_KEEP = prove
 (`!s t. ht_seal_scan s t ==>
    ht_poly_saved s t /\ read R10 t = read R10 s /\ read RAX t = read RAX s`,
  REWRITE_TAC[ht_seal_scan;ht_poly_saved] THEN HT_READ_FRAME_TAC);;

let HT_SEAL_EMPTY = prove
 (`!pc upper. ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\
          read RIP s = word(pc + (if upper then 150 else 240)) /\ read R11 s = word 0)
     (\s. read RIP s = word(pc+408)) ht_seal_scan`,
  REWRITE_TAC[ht_seal_scan;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `upper:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SEAL_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_scan_spec =
 `!pc upper w n a q. n < 196608 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ ht_seal_search pc upper w (SUC n) a s /\
          read (memory :> bytes64 (ht_cell (ht_seal_table upper w) n)) s = q)
     (\s. if q = a then read RIP s = word(pc + (if upper then 172 else 258))
          else ht_seal_search pc upper w n a s)
     ht_seal_scan`;;

let HT_SEAL_SCAN = prove
 (ht_seal_scan_spec,
  REWRITE_TAC[ht_seal_scan;SOME_FLAGS;ht_seal_search;ht_cell;ht_seal_table] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n /\ ~(word(SUC n):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 196608 ==> n < 2 EXP 64 /\ SUC n < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  BOOL_CASES_TAC `upper:bool` THEN REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SEAL_EXEC [1] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(n+1)) (word 1):int64 = word n`]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_add w (word 1572864)) (word (8 * n)):int64 =
     word_add w (word (8 * n + 1572864))`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC [4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_find_spec =
 `!js pc types nodes m upper w a j.
    ht_codes types /\ ht_codes nodes /\
    ht_seal_ref types nodes (word_ushr a 32) (ht_seal_id a) j /\
    ht_seal_store types nodes m (ht_seal_table upper w) js /\ LENGTH js <= 196608 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\
          ht_seal_search pc upper w (LENGTH js) a s /\ read memory s = m)
     (\s. read RIP s = word(pc+408) \/
          read RIP s = word(pc + (if upper then 172 else 258)) /\ MEM j js)
     (\s t. ht_poly_saved s t /\ read R10 t = read R10 s)`;;

let HT_SEAL_FIND = prove
 (ht_seal_find_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;HT_SEAL_STORE;LENGTH;MEM] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPECL [`pc:num`;`upper:bool`] HT_SEAL_EMPTY) THENL
     [ASM_MESON_TAC[ht_seal_search];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SEAL_SCAN_KEEP];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  let q = `read (bytes64 (ht_cell (ht_seal_table upper w) (LENGTH(t:ht_seal_job list)))) (m:int64->byte)` in
  MP_TAC(SPECL [`pc:num`;`upper:bool`;`w:int64`;`LENGTH(t:ht_seal_job list)`;`a:int64`;q] HT_SEAL_SCAN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC (mk_eq(q,`a:int64`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_SCAN_KEEP) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    SUBGOAL_THEN `j:ht_seal_job = h` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_SEAL_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`types:num->type->bool`;`nodes:num->term->bool`;
                            `word_ushr (a:int64) 32`;`ht_seal_id a`] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ASSUME (mk_eq(q,`a:int64`))]) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPECL [`pc:num`;`types:num->type->bool`;`nodes:num->term->bool`;`m:int64->byte`;
                  `upper:bool`;`w:int64`;`a:int64`;`j:ht_seal_job`] ih)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_seal_mc` THEN
    UNDISCH_TAC `ht_poly_saved s u` THEN REWRITE_TAC[ht_poly_saved] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];MATCH_MP_TAC HT_POLY_SAVE_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;
