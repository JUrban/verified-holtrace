(* The final result of a constructor occupies just one wire slot. *)
needs "../outer-proof/tyresolve.ml";;

let ht_tycommit_mc = define_assert_from_elf "ht_tycommit_mc" "../tycommit.o"
  [0x48;0x85;0xc0;0x74;0x19;0x48;0x8b;0x4b;0x68;0x48;0x3b;0x4b;
   0x70;0x73;0x10;0x48;0x8b;0x53;0x60;0x48;0x89;0x04;0xca;0x48;
   0xff;0xc1;0x48;0x89;0x4b;0x68;0xc3;0x31;0xc0;0xc3];;

let HT_TYCOMMIT_EXEC = X86_MK_EXEC_RULE ht_tycommit_mc;;

let ht_tc_changes = new_definition
 `ht_tc_changes ctx tb limit =
    MAYCHANGE [RIP;RSP;RAX;RCX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 104))] ,,
    MAYCHANGE [memory :> bytes(tb,8*limit)]`;;

let ht_tc_writes = new_definition
 `ht_tc_writes (ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,
                  tb:int64,tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num) =
    [(word_add ctx (word 104),8);(tb,8*tymax)]`;;

let ht_tc_frame = new_definition
 `ht_tc_frame layout s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected (ht_tc_writes layout) s t`;;

let HT_TC_FRAME = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots s t.
    ht_tc_changes ctx tb tymax s t ==>
    ht_tc_frame (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s t`,
  REWRITE_TAC[ht_tc_changes;ht_tc_frame;ht_tc_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TC_ZERO = prove
 (`!layout pc stack ra.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_tycommit_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
      (\s. ht_tyr_bad stack ra s)
      (ht_tc_frame layout)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]` THEN
  REWRITE_TAC[subsumed;ht_tc_frame;ht_tyr_bad;SOME_FLAGS] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC);
    X86_SIM_TAC HT_TYCOMMIT_EXEC [1;2;3]]);;

let ht_tc_spec =
 `!ctx base cap tbl tb limit ks ws id pc stack ra.
    ~(id = word 0) /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    PAIRWISE nonoverlapping [(ctx,152);(base,16*cap);(tbl,8*(2 EXP 28));(tb,8*limit)] /\
    ALLPAIRS nonoverlapping [(word pc,34);(stack,8)] [(ctx,152);(tb,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tycommit_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RAX s = id /\
           ht_type_fields ctx base cap tbl tb limit (LENGTH ks) (LENGTH ws) s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena tb ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if LENGTH ws < limit then
             read RAX s = id /\
             ht_type_fields ctx base cap tbl tb limit (LENGTH ks) (SUC(LENGTH ws)) s /\
             ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
             ht_arena tb (CONS id ws) s
            else read RAX s = word 0))
      (ht_tc_changes ctx tb limit)`;;

let HT_TC_PUT = prove
 (ht_tc_spec,
  REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;ht_tc_changes;SOME_FLAGS;GSYM VAL_EQ_0;
              ht_type_fields;HT_ARENA_CONS;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ws:int64 list)):int64) = LENGTH ws /\
                val(word limit:int64) = limit /\ cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TYCOMMIT_EXEC (1--5) THEN
  ASM_CASES_TAC `LENGTH(ws:int64 list) < limit` THENL
   [SUBGOAL_THEN `~(limit <= LENGTH(ws:int64 list))`
      (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_TYCOMMIT_EXEC (6--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ADD1;WORD_ADD];
    SUBGOAL_THEN `limit <= LENGTH(ws:int64 list)`
      (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC HT_TYCOMMIT_EXEC [6;7] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0]]);;

let ht_tc_site = new_definition
 `ht_tc_site layout pc stack <=>
    ht_space layout /\
    ALLPAIRS nonoverlapping [(word pc,34);(stack,8)] (ht_regions layout)`;;

let ht_tycommit_spec =
 `!prior old layout us vs ty id pc stack ra.
    ht_tc_site layout pc stack /\ ~(id = word 0) /\ prior (val id) ty
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tycommit_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = FST layout /\ read RAX s = id /\
           ht_known prior old layout us vs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            read RAX s = id /\ ht_known prior old layout (CONS ty us) vs s))
      (ht_tc_frame layout)`;;

let HT_TYCOMMIT_MACHINE = prove
 (ht_tycommit_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ensures;FST] THEN
  MAP_EVERY X_GEN_TAC ([`prior:num->type->bool`;`old:num->term->bool`] @
    striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_known;ht_types_store;ht_dictionary] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_tc_site;ht_space;ht_regions;ALLPAIRS;ALL;PAIRWISE]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  MP_TAC (SPECL [`ctx:int64`;`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;`tymax:num`;
    `ks:int64 list`;`tys:int64 list`;`id:int64`;`pc:num`;`stack:int64`;`ra:int64`] HT_TC_PUT) THEN
  REWRITE_TAC[PAIRWISE;ALL;ALLPAIRS] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status")))
     (ASSUME_TAC o SPEC_ALL o MATCH_MP HT_TC_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "status" MP_TAC THEN COND_CASES_TAC THENL
   [STRIP_TAC;SIMP_TAC[]] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_tc_frame))) THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[ht_known] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_NAMES;
    REWRITE_TAC[ht_types_store] THEN MAP_EVERY EXISTS_TAC [`ks:int64 list`;`CONS (id:int64) tys`] THEN
    ASM_REWRITE_TAC[LENGTH;ARITH_RULE `SUC a <= b <=> a < b`;ht_dictionary;HT_ENTRIES_CONS;ht_type_slot] THEN
    EXISTS_TAC `val(id:int64)` THEN ASM_SIMP_TAC[WORD_VAL] THEN NO_TAC;
    MATCH_MP_TAC HT_KEEP_TERMS] THEN
  MAP_EVERY EXISTS_TAC [`ht_tc_writes (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)`;
                        `s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_term_regions;ht_tc_writes;ALLPAIRS;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;
