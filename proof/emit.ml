(* The payload result arrives in RAX and RDX. Append one declaration
   even on a dictionary hit. Retain the greater of old size and ID. *)
needs "../../proof/result.ml";;

let ht_emit_mc = define_assert_from_elf "ht_emit_mc" "../emit.o"
 [0x48;0x39;0xce;0x73;0x1b;0x48;0x85;0xc0;0x74;0x16;0x49;0x89;
  0xc1;0x49;0xc1;0xe1;0x20;0x49;0x09;0xd1;0x4c;0x89;0x0c;0xf7;
  0x4c;0x39;0xc0;0x49;0x0f;0x42;0xc0;0xc3;0x31;0xc0;0xc3];;

let HT_EMIT_EXEC = X86_MK_EXEC_RULE ht_emit_mc;;

let HT_EMIT_REF = prove
 (`!i ty. i < 2 EXP 31 /\ ty < 2 EXP 31 ==>
    word_or (word_shl (word i) 32) (word ty) = ht_ref i ty`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word ty:int32):int64 = word ty` ASSUME_TAC THENL
   [REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 32`];ALL_TAC] THEN
  REWRITE_TAC[ht_ref] THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(ASSUME `word_zx (word ty:int32):int64 = word ty`)] THEN
  SUBGOAL_THEN `word_zx (word i:int64):int32 = word i`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM th]) THENL
   [REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 64`];ALL_TAC] THEN
  BITBLAST_TAC);;

let HT_EMIT_REJECT = prove
 (`!n cap id pc stack ra.
     n < 2 EXP 64 /\ cap < 2 EXP 64 /\ (cap <= n \/ id = word 0)
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_emit_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            read RSI s = word n /\ read RCX s = word cap /\ read RAX s = id)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = word 0)
       (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n /\ val(word cap:int64) = cap` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ASM_MESON_TAC[MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ASM_CASES_TAC `n < cap` THENL
   [SUBGOAL_THEN `id:int64 = word 0` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
     [ASM_MESON_TAC[NOT_LT];ALL_TAC] THEN
    X86_STEPS_TAC HT_EMIT_EXEC (1--6);
    X86_STEPS_TAC HT_EMIT_EXEC (1--4)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ENTRIES_CONS = prove
 (`!R:A->int64->bool. !xs ws x w.
     ht_entries R (CONS x xs) (CONS w ws) <=> R x w /\ ht_entries R xs ws`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_entries;LENGTH;SUC_INJ] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [prove (`(!i. P i) <=> P 0 /\ (!i. P(SUC i))`, MESON_TAC[num_CASES])]
  THEN REWRITE_TAC[LT_0;LT_SUC;EL;HD;TL] THEN MESON_TAC[]);;

let HT_EMIT_STORE = prove
 (`!base ws cap count i ty ts dc db heads pc stack ra.
     LENGTH ws < cap /\ cap <= 2 EXP 61 /\ count < 2 EXP 31 /\
     0 < i /\ i < 2 EXP 31 /\ ty < 2 EXP 31 /\
     nonoverlapping (word pc,LENGTH ht_emit_mc) (base,8 * cap) /\
     nonoverlapping (base,8 * cap) (db,16*dc) /\
     nonoverlapping (base,8 * cap) (heads,8*(2 EXP 28)) /\
     nonoverlapping (stack,8) (base,8 * cap)
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_emit_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            read RDI s = base /\ read RSI s = word(LENGTH ws) /\ read RCX s = word cap /\
            read R8 s = word count /\ read RAX s = word i /\ read RDX s = word ty /\
            ht_dictionary (ht_term_hash dc) dc db heads (2 EXP 28) ts s /\
            ht_arena base ws s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = word(MAX count i) /\
            ht_dictionary (ht_term_hash dc) dc db heads (2 EXP 28) ts s /\
            ht_arena base (CONS (ht_ref i ty) ws) s)
       (MAYCHANGE [RIP;RSP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes64 (word_add base (word(8 * LENGTH ws)))])`,
  REWRITE_TAC[fst HT_EMIT_EXEC;SOME_FLAGS;HT_ARENA_CONS;ht_arena;ht_dictionary;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH (ws:int64 list)):int64) = LENGTH ws /\
                val(word cap:int64) = cap /\ val(word count:int64) = count /\
                val(word i:int64) = i` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EMIT_EXEC [1;2] THEN
  SUBGOAL_THEN `~(val(word i:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_EMIT_EXEC [3;4;5;6;7;8;9;10;11] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_EMIT_REF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let ht_emit_post = new_definition
 `ht_emit_post names types nodes vs ts r base cap dc db heads s <=>
   (if val(read RAX s) = 0 then r = NONE \/ LENGTH ts = dc \/ LENGTH vs = cap
    else
     LENGTH vs < cap /\
     ?tm ws' ts' nodes'.
       r = SOME tm /\ ht_arena base ws' s /\
       ht_dictionary (ht_term_hash dc) dc db heads (2 EXP 28) ts' s /\
       ht_entries (ht_reference types nodes') (CONS tm vs) ws' /\
       ht_dag names types nodes' ts' /\ LENGTH ts' = val(read RAX s) /\
       (!i x. nodes i x ==> nodes' i x))`;;

let HT_CONTINUE = prove
 (`!step:A->A->bool. !P Q s.
    eventually step P s ==> (!t. P t ==> Q t) ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

let HT_EMIT_DECL = prove
 (`!names types nodes vs ts r base ws cap dc db heads pc stack ra.
     ht_entries (ht_reference types nodes) vs ws /\
     LENGTH ws <= cap /\ cap <= 2 EXP 61 /\ LENGTH ts <= dc /\ dc < 2 EXP 31 /\
     nonoverlapping (word pc,LENGTH ht_emit_mc) (base,8 * cap) /\
     nonoverlapping (base,8 * cap) (db,16*dc) /\
     nonoverlapping (base,8 * cap) (heads,8*(2 EXP 28)) /\
     nonoverlapping (stack,8) (base,8 * cap)
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_emit_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            read RDI s = base /\ read RSI s = word(LENGTH ws) /\ read RCX s = word cap /\
            read R8 s = word(LENGTH ts) /\ ht_arena base ws s /\
            ht_decl_post names types nodes ts r dc db heads s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            ht_emit_post names types nodes vs ts r base cap dc db heads s)
       (MAYCHANGE [RIP;RSP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes64 (word_add base (word(8 * LENGTH ws)))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ASM_CASES_TAC `cap <= LENGTH (ws:int64 list) \/ read RAX s = word 0` THENL
   [MP_TAC(SPECL [`LENGTH(ws:int64 list)`;`cap:num`;`read RAX s`;
         `pc:num`;`stack:int64`;`ra:int64`] HT_EMIT_REJECT) THEN
    ASM_SIMP_TAC[ensures;ARITH_RULE `n <= c ==> c <= 2 EXP 61 ==> n < 2 EXP 64`;
                 ARITH_RULE `c <= 2 EXP 61 ==> c < 2 EXP 64`] THEN
    DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
    BETA_TAC THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `LENGTH(vs:term list) = LENGTH(ws:int64 list)` SUBST1_TAC THENL
       [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
      ASM_CASES_TAC `cap <= LENGTH(ws:int64 list)` THENL
       [DISJ2_TAC THEN DISJ2_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s = word 0` ASSUME_TAC THENL
       [ASM_MESON_TAC[];ALL_TAC] THEN
      UNDISCH_TAC `ht_decl_post names types nodes ts r dc db heads s` THEN
      ASM_REWRITE_TAC[ht_decl_post;VAL_WORD_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[subsumed] (prove
      (`(MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])
       subsumed
       (MAYCHANGE [RIP;RSP;RAX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes64 (word_add base (word(8 * LENGTH (ws:int64 list))))])`,
       REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ws:int64 list) < cap /\ ~(val(read RAX s) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE;VAL_EQ_0];ALL_TAC] THEN
  UNDISCH_TAC `ht_decl_post names types nodes ts r dc db heads s` THEN
  ASM_REWRITE_TAC[ht_decl_post] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < val(read RAX s) /\ val(read RAX s) <= LENGTH(ts':int64 list)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_DAG_GRAPH;HT_GRAPH_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ts':int64 list) <= dc` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_dictionary];ALL_TAC] THEN
  SUBGOAL_THEN `val(read RAX s) < 2 EXP 31 /\ LENGTH(ts:int64 list) < 2 EXP 31`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`base:int64`;`ws:int64 list`;`cap:num`;`LENGTH(ts:int64 list)`;
     `val(read RAX s)`;`val(read RDX s)`;`ts':int64 list`;`dc:num`;`db:int64`;
     `heads:int64`;`pc:num`;`stack:int64`;`ra:int64`] HT_EMIT_STORE) THEN
  ASM_REWRITE_TAC[ensures;WORD_VAL] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(read RAX u) = LENGTH(ts':int64 list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(MAX (LENGTH(ts:int64 list)) (val(read RAX s)) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (vs:term list) < cap` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_emit_post] THEN
  MAP_EVERY EXISTS_TAC [`tm:term`;`CONS (ht_ref (val(read RAX s)) (val(read RDX s))) ws`;
        `ts':int64 list`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[HT_ENTRIES_CONS] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_reference] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_REFERENCES_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`types:num->type->bool`;`nodes:num->term->bool`] THEN ASM_REWRITE_TAC[]]);;
