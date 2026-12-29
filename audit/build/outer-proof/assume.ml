(* Exact representatives for the assumption rule in the claim path. *)
needs "../outer-proof/claim_insert.ml";;

let ht_assume_mc = define_assert_from_elf "ht_assume_mc" "../assume.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x55;0x75;0x65;0x48;0x8b;
   0x97;0xc8;0x00;0x00;0x00;0x48;0x8b;0x8f;0xb0;0x00;0x00;0x00;
   0x4c;0x8b;0x04;0xca;0x49;0x8d;0x40;0x02;0x48;0x39;0x44;0xca;
   0x08;0x75;0x45;0x4c;0x8b;0x8f;0xb8;0x00;0x00;0x00;0x48;0x8b;
   0x57;0x78;0x48;0x8b;0x8f;0xa0;0x00;0x00;0x00;0x48;0x8b;0x04;
   0xca;0x4b;0x8b;0x0c;0xc1;0x48;0x39;0x04;0xca;0x75;0x25;0x4b;
   0x8b;0x4c;0xc1;0x08;0x48;0x39;0x04;0xca;0x75;0x1a;0x48;0x8b;
   0x57;0x20;0x89;0xc0;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;
   0x83;0x3c;0x02;0x00;0x75;0x06;0xb8;0x01;0x00;0x00;0x00;0xc3;
   0x31;0xc0;0xc3] );;

let HT_ASSUME_EXEC = X86_MK_EXEC_RULE ht_assume_mc;;

let ht_assume_route_spec =
 `!pc ctx op. ensures x86
     (\s. bytes_loaded s (word pc) ht_assume_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = op)
     (\s. read RIP s = word(pc + (if op = word 85 then 10 else 111)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_assume_shape_spec =
 `!pc ctx ends n start stop.
    n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_assume_mc /\ read RIP s = word(pc + 10) /\
          read RDI s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          ht_boundary ends n s = start /\ ht_boundary ends (n+1) s = stop)
     (\s. if stop = word_add start (word 2)
          then read RIP s = word(pc + 39) /\ read R8 s = start
          else read RIP s = word(pc + 108))
     (MAYCHANGE [RIP;RAX;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;


let HT_ASSUME_ROUTE = prove
 (ht_assume_route_spec,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `op:int64 = word 85` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ASSUME_SHAPE = prove
 (ht_assume_shape_spec,
  REWRITE_TAC[SOME_FLAGS;ht_boundary;ARITH_RULE `8*(n+1)=8*n+8`] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ASSUME_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `stop:int64 = word_add start (word 2)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [6] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_assume_test_spec =
 `!pc stack ra ctx cells slots tb start left w h p k hi pi.
    start < 2 EXP 64 /\ left < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_assume_mc /\ read RIP s = word(pc + 39) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read R8 s = word start /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word left /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add slots (word(8*left)))) s = w /\
          read (memory :> bytes64 (word_add cells (word(8*start)))) s = hi /\
          read (memory :> bytes64 (word_add cells (word(8*(start+1))))) s = pi /\
          read (memory :> bytes64 (word_add slots (word(8*val hi)))) s = h /\
          read (memory :> bytes64 (word_add slots (word(8*val pi)))) s = p /\
          read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx w:int32)))) s = k)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = (if h = w /\ p = w /\ k = word 0 then word 1 else word 0))
     (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_assume_branch_tac i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC cond THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_ASSUME_EXEC [i+1;i+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let HT_ASSUME_TEST = prove
 (ht_assume_test_spec,
  REWRITE_TAC[SOME_FLAGS;ht_claim_word;ht_key_addr;ARITH_RULE `8*(n+1)=8*n+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word start:int64) = start /\ val(word left:int64) = left`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ASSUME_EXEC (1--6) THEN
  ht_assume_branch_tac 7 `h:int64 = w` THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [8;9] THEN
  ht_assume_branch_tac 10 `p:int64 = w` THEN
  X86_STEPS_TAC HT_ASSUME_EXEC (11--15) THEN
  ht_assume_branch_tac 16 `k:int64 = word 0` THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [17;18] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ASSUME_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_assume_mc /\ read RIP s = word(pc + 108) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ASSUME_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_GOAL_TYPE_ROOT = prove
 (`!nb tb mb names types nodes s p packed.
     ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes p packed ==>
     types (val (word_zx (word_zx packed:int32):int64)) (typeof p)`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH;ht_reference] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 31 /\ f < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `f < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_REF_HALVES;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let HT_GOAL_SAME_WORD = prove
 (`!nb tb mb names types nodes s p q w.
     ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes p w /\
     ht_reference types nodes q w ==> p = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nodes (val(word_ushr (w:int64) 32)) (p:term) /\ nodes (val(word_ushr (w:int64) 32)) q`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_GOAL_ROOT];ALL_TAC] THEN
  UNDISCH_TAC `ht_goal_graph nb tb mb names types nodes s` THEN
  REWRITE_TAC[ht_goal_graph] THEN ASM_MESON_TAC[HT_DAG_EQUALITY]);;

let HT_GOAL_BOOL_WORD = prove
 (`!nb tb mb names types nodes s t w.
     ht_goal_graph nb tb mb names types nodes s /\ ht_reference types nodes t w /\
     read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx w:int32)))) s = word 0
     ==> ht_wt t /\ typeof t = Bool`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nodes (val(word_ushr (w:int64) 32)) (t:term) /\
                types (val(word_zx (word_zx (w:int64):int32):int64)) (typeof t)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_GOAL_ROOT;HT_GOAL_TYPE_ROOT];ALL_TAC] THEN
  UNDISCH_TAC `ht_goal_graph nb tb mb names types nodes s` THEN
  REWRITE_TAC[ht_goal_graph;HT_WT] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_DAG_WT];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;`typeof t`] HT_KEY_BOOL) THEN
  MATCH_MP_TAC (ISPECL [`ht_tykey names`;`types:num->type->bool`;`ks:int64 list`;
    `word_zx (word_zx (w:int64):int32):int64`;`typeof t`;`tb:int64`;`s:x86state`;`word 0:int64`] HT_GRAPH_FETCH) THEN
  ASM_REWRITE_TAC[]);;

let HT_ASSUME_CLAIM = prove
 (`!nb tb mb names types nodes s t a p w db.
     ht_goal_graph nb tb mb names types nodes s /\
     ht_reference types nodes t w /\ ht_reference types nodes a w /\
     ht_reference types nodes p w /\
     read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx w:int32)))) s = word 0
     ==> ht_direct (HAssume t) db [a] p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a:term = t /\ p:term = t /\ ht_wt t /\ typeof t = Bool`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[HT_GOAL_SAME_WORD];ASM_MESON_TAC[HT_GOAL_SAME_WORD];
                           ASM_MESON_TAC[HT_GOAL_BOOL_WORD];ASM_MESON_TAC[HT_GOAL_BOOL_WORD]];
    ASM_REWRITE_TAC[ht_direct;ht_emit_claim;ht_image;ht_local_list;PAIRWISE;ALL;MAP;set_of_list]]);;

let HT_ASSUME_LOOKUP = prove
 (`!cells ends used tms db s slots types nodes ws n h p.
    ht_archive cells ends used tms (CONS (h,p) db) s /\ used < 2 EXP 64 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ LENGTH db = n ==>
    ?start. ht_boundary ends n s = word start /\ ht_boundary ends (n+1) s = word used /\
      start < 2 EXP 64 /\
      (word used:int64 = word_add (word start) (word 2)
       ==> ?a. h = [a] /\ ht_reference types nodes a (ht_claim_word cells slots start s) /\
               ht_reference types nodes p (ht_claim_word cells slots (start+1) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
    `CONS (h,p) (db:(term list#term)list)`;`s:x86state`;`slots:int64`;
    `types:num->type->bool`;`nodes:num->term->bool`;`ws:int64 list`;`n:num`;
    `h:term list`;`p:term`] HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_slot;LENGTH;LT;ARITH_RULE `SUC n - 1 - n = 0`;EL;HD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[LENGTH;ASSUME `LENGTH (db:(term list#term)list) = n`] o
    CONJUNCT1 o REWRITE_RULE[ht_archive] o check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
  EXISTS_TAC `start:num` THEN REWRITE_TAC[ARITH_RULE `n+1 = SUC n`] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ASM_MESON_TAC[];ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `word(start+LENGTH (h:term list)+1):int64 = word_add (word start) (word 2)`
    MP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD_ASSOC;WORD_ADD;
     WORD_RULE `word_add a b:int64 = word_add a c <=> b = c`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN REWRITE_TAC[GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
  SUBGOAL_THEN `LENGTH (h:term list) + 1 < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `2 < 2 EXP 64`;ARITH_RULE `n+1 = 2 <=> n = SUC 0`;
               LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:term` (X_CHOOSE_THEN `l:term list` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a:term` THEN FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
  UNDISCH_TAC `ht_reference types nodes p (ht_claim_word cells slots (start + LENGTH (h:term list)) s)` THEN
  ASM_REWRITE_TAC[LENGTH;EL;HD;ADD_CLAUSES;ARITH;ADD1] THEN MESON_TAC[]);;
