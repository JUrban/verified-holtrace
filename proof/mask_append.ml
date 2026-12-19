(* The fast path publishes a fresh projected key and a zero link. Its
   only remaining writes are the used count and the new filter word. *)
needs "../../proof/mask_code.ml";;

let HT_MAFTER_WRITE = prove
 (`!named types nodes ks used k t p cap base tbl masks s.
    ht_codes named /\ ht_codes types /\
    ht_graph (ht_lkey named types) nodes ks /\ ht_plain_prefix named nodes used /\
    named (SUC used) t /\ ht_lkey named types nodes k (ht_localize t []) /\
    ~bit 31 (ht_proj_mask (ht_named_id named) (ht_localize t [])) /\
    LENGTH ks < cap /\ cap < 2 EXP 31 /\
    ht_dictionary (ht_mhash cap named types nodes) cap base tbl (2 EXP 24) ks s /\
    ht_mmasks named nodes (LENGTH ks) masks s /\
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(SUC(LENGTH ks)) /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    read (memory :> bytes64 (word_add base (word(16*LENGTH ks)))) s = k /\
    read (memory :> bytes64 (word_add base (word(16*LENGTH ks+8)))) s = word 0 /\
    read (memory :> bytes32 (word_add masks (word(4*SUC(LENGTH ks))))) s =
      ht_proj_mask (ht_named_id named) (ht_localize t []) /\
    read RAX s = word(SUC(LENGTH ks))
    ==> ~(read RAX s = word 0) /\
        ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(read RAX s) = SUC(LENGTH(ks:int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[VAL_WORD_0;NOT_SUC];ALL_TAC] THEN
  MP_TAC(SPECL [`ht_hash cap`;`2 EXP 24`;`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`k:int64`;`t:term`;
      `cap:num`;`base:int64`;`tbl:int64`;`s:x86state`] HT_PROJECT_APPEND) THEN
  ASM_REWRITE_TAC[GSYM ht_mhash;HT_HASH_BOUND;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_moutput] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ht_add_graph nodes (SUC (LENGTH (ks:int64 list))) (ht_localize t [])`;
    `CONS (k:int64) ks`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_mstore;LENGTH] THEN
    UNDISCH_TAC `ht_mmasks named nodes (LENGTH (ks:int64 list)) masks s` THEN
    REWRITE_TAC[ht_mmasks;ht_add_graph] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND];ASM_MESON_TAC[]];
    REWRITE_TAC[ht_add_graph] THEN ASM_MESON_TAC[]]);;

let ht_mappend_spec =
 `!pc p cap base tbl masks named types nodes ks used k t flag.
    ht_codes named /\ ht_codes types /\ ht_plain_prefix named nodes used /\
    named (SUC used) t /\ ht_lkey named types nodes k (ht_localize t []) /\
    word_zx (flag:int64) = ht_proj_mask (ht_named_id named) (ht_localize t []) /\
    ~bit 31 (word_zx flag:int32) /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(p,40);(masks,4*(cap+1))]
                           [(base,16*cap);(tbl,8*(2 EXP 24))] /\
    nonoverlapping (p,40) (masks,4*(cap+1)) /\
    ALL (nonoverlapping (word pc,LENGTH ht_mproject_mc))
        [(p,40);(masks,4*(cap+1));(base,16*cap)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+238) /\
           read RDI s = p /\ read RSI s = k /\ read RDX s = flag /\
           ht_mstore named types nodes ks p cap base tbl masks s)
      (\s. read RIP s = word(pc + (if read RAX s = word 0 then 326 else 295)) /\
           ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s)
      (MAYCHANGE [RIP;RAX;R9;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
       MAYCHANGE [memory :> bytes(masks,4*(cap+1));memory :> bytes(base,16*cap)])`;;

let HT_MAPPEND = prove
 (ht_mappend_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_MPROJECT_EXEC;SOME_FLAGS;
              ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN GLOBALIZE_PRECONDITION_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                val(word cap:int64) = cap` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MPROJECT_EXEC (1--3) THEN
  ASM_CASES_TAC `LENGTH(ks:int64 list) < cap` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[GSYM NOT_LT;th]) THEN
    ASSUME_TAC th) THENL
   [ALL_TAC;
    X86_STEPS_TAC HT_MPROJECT_EXEC [4;5] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_moutput] THEN MONOTONE_MAYCHANGE_TAC] THEN
  X86_STEPS_TAC HT_MPROJECT_EXEC (4--6) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_shl (word n) 4) x:int64 = word_add x (word(16*n))`]) THEN
  X86_STEPS_TAC HT_MPROJECT_EXEC (7--9) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word i) (word 1):int64 = word(SUC i)`]) THEN
  X86_STEPS_TAC HT_MPROJECT_EXEC (10--13) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `val(word(SUC(LENGTH(ks:int64 list))):int64) = SUC(LENGTH ks)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;NOT_LT;
      ASSUME `word_zx (flag:int64) = ht_proj_mask (ht_named_id named) (ht_localize t [])`])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(read RAX s13 = word 0) /\
        ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s13`
      STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MAFTER_WRITE THEN MAP_EVERY EXISTS_TAC
      [`ks:int64 list`;`used:num`;`k:int64`] THEN
    ASM_REWRITE_TAC[ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads];
    ASM_REWRITE_TAC[] THEN MONOTONE_MAYCHANGE_TAC]);;
