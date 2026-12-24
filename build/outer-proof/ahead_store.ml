(* The operand reader uses a private stack area. Access to the live
   stores at the witness call is justified once for all named layouts. *)
needs "../outer-proof/ahead.ml";;
needs "../outer-proof/decl_footprint.ml";;

let ht_ah_separate = new_definition
 `ht_ah_separate (region:A->int64#num) names live scratch stack layout cells ends room limit <=>
    PAIRWISE nonoverlapping (MAP region names) /\
    ALL (\r. MEM r names /\ ~(r = scratch)) live /\ MEM scratch names /\
    MAP region live = APPEND (ht_regions layout) (ht_proof_regions (FST layout) cells ends room limit) /\
    region scratch = ht_ah_area stack`;;

let HT_AH_STORES = prove
 (`!region:A->int64#num. !names live scratch stack layout cells ends room limit tys tms db s t.
    ht_ah_separate region names live scratch stack layout cells ends room limit /\
    ht_ah_keep stack s t /\ ht_decls layout tys tms s /\
    ht_proof_store (FST layout) cells ends room limit tms db s ==>
    ht_decls layout tys tms t /\ ht_proof_store (FST layout) cells ends room limit tms db t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ah_separate;ht_ah_keep] THEN STRIP_TAC THEN
  W(fun (_,goal) ->
    let prop = mk_abs(`t:x86state`,goal) in
    MATCH_MP_TAC (BETA_RULE(ISPECL [`region:A->int64#num`;`names:A list`;`live:A list`;
        `[scratch]:A list`;prop;`s:x86state`;`t:x86state`] HT_NAMED_FRAME))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM;GSYM ALLPAIRS_MEM;MEM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[];ASM_MESON_TAC[];
    MATCH_MP_TAC HT_FOOTPRINT_AND THEN REWRITE_TAC[ETA_AX;HT_DECLS_FOOTPRINT;HT_STORE_FOOTPRINT];
    ASM_REWRITE_TAC[MAP]]);;

let ht_ah_result = new_definition
 `ht_ah_result stack ra tys tms db args s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
      ?u j i rest ty p w.
       ht_decode_trio (LENGTH tys) (LENGTH tms) (LENGTH db) args = SOME(u,j,i,rest) /\
       ht_slot (tys:type list) u ty /\ ht_slot tms j p /\ ht_slot (db:(term list#term)list) i ([],Comb p w) /\
       read R14 s = word u /\ read RBP s = word j /\ read RSI s = word i /\
       read R15 s = word(LENGTH rest))`;;

let HT_AH_SLOTS = prove
 (`!tys:type list. !tms:term list. !db:(term list#term)list. !args u j i rest.
    ht_decode_trio (LENGTH tys) (LENGTH tms) (LENGTH db) args = SOME(u,j,i,rest) ==>
    (?ty. ht_slot tys u ty) /\ (?p. ht_slot tms j p) /\ (?h q. ht_slot db i (h,q))`,
  REWRITE_TAC[HT_DECODE_TRIO;GSYM EXISTS_PAIR_THM] THEN MESON_TAC[HT_ABS_SLOT_EXISTS]);;

let ht_ahead_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout cells ends room limit tys tms db.
    LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    ALL (nonoverlapping (ht_ah_area stack)) [(word pc,555);(a,LENGTH bs);(tbl,512)] /\
    ctx = FST layout /\ ht_space layout /\
    ht_ah_separate region names live scratch stack layout cells ends room limit ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ahead_mc /\ read RIP s = word pc /\
          read (memory :> bytes64 stack) s = ra /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH tys) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
          ht_decls layout tys tms s /\ ht_proof_store ctx cells ends room limit tms db s)
     (ht_ah_result stack ra tys tms db (MAP val bs))
     (ht_ah_keep stack)`;;

let HT_AHEAD_MACHINE = prove
 (ht_ahead_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`a:int64`;`bs:byte list`;`tbl:int64`;
    `LENGTH(tys:type list)`;`LENGTH(tms:term list)`;`LENGTH(db:(term list#term)list)`;
    `ra:int64`] HT_AH_RESOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ah_failed;ht_ah_next] THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ah_result];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AH_SLOTS) THEN
  MP_TAC (SPECL [`pc+54`;`stack:int64`;`ra:int64`;`ctx:int64`;`i:num`;`j:num`;
      `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`tms:term list`;
      `db:(term list#term)list`;`h:term list`;`q:term`;`p:term`] HT_WITNESS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (fun h -> if lhs(concl h) = `ctx:int64` then
      REWRITE_TAC[h] THEN RULE_ASSUM_TAC(REWRITE_RULE[h;ALL]) else failwith "context") THEN
    MP_TAC (SPEC_ALL HT_AH_STORES) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_AHEAD_BYTES THEN MATCH_MP_TAC HT_AH_CODE THEN
      MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_AH_RETURN THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_GOAL_VIEW THEN EXISTS_TAC `tys:type list` THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_AH_SAVED)) THEN
  SUBGOAL_THEN `ht_ah_keep stack s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AH_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ah_result] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`i:num`;`rest:num list`;`ty:type`;`p:term`;`w:term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_AH_INDEX = prove
 (`!n xs i ys. ht_abs_index n xs i ys ==>
     ht_read_index n xs = SOME(n-1-i,ys)`,
  REWRITE_TAC[HT_READ_INDEX] THEN MESON_TAC[HT_ABS_INDEX;ht_distance]);;

let HT_AH_SUBSET = prove
 (`!policy ds tys tms db args u j i rest ty p w name absname repname vs.
    ht_full_db policy ds db /\
    ht_decode_trio (LENGTH tys) (LENGTH tms) (LENGTH db) args = SOME(u,j,i,rest) /\
    ht_slot tys u ty /\ ht_slot tms j p /\ ht_slot db i ([],Comb p w) /\
    ht_descriptor rest = SOME(CONS name (CONS absname (CONS repname vs))) /\
    typeof p = Fun ty Bool ==>
    let d = HSubset name (ht_new_index ds name) absname repname vs p in
    ht_full_subset ds tys tms (LENGTH db) args = SOME(d,LENGTH db-1-i) /\
    ht_subset_test ds db (LENGTH db-1-i) d /\ ht_inhabited policy ds d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_TRIO;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_subset_test ds db (LENGTH db-1-i)
    (HSubset name (ht_new_index ds name) absname repname vs p)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_WITNESS_SUBSET THEN MAP_EVERY EXISTS_TAC
      [`policy:term->bool`;`w:term`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_AH_INDEX)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN
    ASM_REWRITE_TAC[ht_full_subset;ht_bind;LET_END_DEF;LET_DEF;HD;TL];
    ASM_MESON_TAC[HT_SUBSET_TEST]]);;
