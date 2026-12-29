(* The two child slots are used only after the hardware bounds checks. *)
needs "../outer-proof/project_bind.ml";;

let ht_cache_read_spec =
 `!named types nodes ks p cap base tbl masks cache used i t s.
    ht_mstore named types nodes ks p cap base tbl masks s /\ cap < 2 EXP 31 /\
    ht_cache named nodes cache used s /\ 0 < i /\ i <= used /\ named i t
    ==> ?j. nodes j (ht_localize t []) /\ 0 < j /\ j < 2 EXP 31 /\
            read (memory :> bytes32 (word_add cache (word(4*i)))) s = word j /\
            read (memory :> bytes32 (word_add masks (word(4*j)))) s =
             ht_proj_mask (ht_named_id named) (ht_localize t [])`;;

let ht_binder_key_spec =
 `!names types named ts wire a x ty s.
    ht_dag names types named ts /\ ht_key_reads ts wire s /\
    named a (Var x ty) /\ a < 2 EXP 31
    ==> ?key b. read (memory :> bytes64 (ht_key_addr wire (word a))) s = key /\
         ht_lo31 key = word b /\ b < 2 EXP 31 /\ types b ty`;;


let HT_CACHE_READ = prove
 (ht_cache_read_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_cache] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:term`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `j:num` THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`j:num`;`ht_localize t []`;`s:x86state`] HT_MCLOSE_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_BINDER_KEY = prove
 (ht_binder_key_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DAG_GRAPH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ht_key names types`;`named:num->term->bool`;
      `ts:int64 list`;`word a:int64`;`Var x ty`;`wire:int64`;`s:x86state`;
      `read (memory :> bytes64 (ht_key_addr wire (word a))) (s:x86state)`] HT_GRAPH_FETCH) THEN
  ASM_SIMP_TAC[HT_PROJECT_U32;ht_key;ht_shape] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ht_pack tag a' b`;`b:num`] THEN
  ASM_SIMP_TAC[HT_UNPACK;ARITH_RULE `0 < 4`]);;

let ht_project_pair_spec =
 `!pc stack p cap base tbl masks names named types nodes ks used target h k wire ts cache tag a b t.
    ht_project_site pc stack p cap base tbl masks /\
    ht_dag names types named ts /\ used < 2 EXP 31 /\
    (tag = 2 \/ tag = 3) /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    ht_shape names types named t tag a b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+64) /\
          read RSP s = stack /\ read RDI s = p /\ read RSI s = ht_pack tag a b /\
          read R10 s = word tag /\ read R9 s = wire /\
          read RBX s = word used /\ read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          read (memory :> bytes64 (word_add p (word 40))) s = cache /\
          ht_key_reads ts wire s /\ ht_cache named nodes cache used s /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RSP s = stack /\ read RDI s = p /\ read RBX s = word used /\
          read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          ht_project_staged pc p cap base tbl masks named types nodes t s)
     (ht_close_changes stack p cap base tbl masks 3145752)`;;

let HT_PROJECT_COMPOUND = prove
 (`!names types named ts t tag a b.
    ht_dag names types named ts /\ (tag = 2 \/ tag = 3) /\
    ht_shape names types named t tag a b ==>
    0 < a /\ 0 < b /\ ?x. named b x /\
      ((tag = 2 /\ ?f. t = Comb f x /\ named a f) \/
       (tag = 3 /\ ?y ty. t = Abs y ty x /\ named a (Var y ty)))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_shape;HT_DAG_GRAPH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[HT_GRAPH_BOUND]);;


let HT_PROJECT_PAIR = prove
 (ht_project_pair_spec,
  REWRITE_TAC[ht_close_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`;`ts:int64 list`;`t:term`;`tag:num`;`a:num`;`b:num`]
     HT_PROJECT_COMPOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:term` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "node"))))) THEN
  SUBGOAL_THEN `cap < 2 EXP 31` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_project_site pc stack p cap base tbl masks` THEN
    SIMP_TAC[ht_project_site;ht_mclose_place];ALL_TAC] THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `?r. read (memory :> bytes32 (word_add cache (word(4*b)))) s0 = r`
    (X_CHOOSE_TAC `r:int32`) THENL [MESON_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_EDGES)
   [`pc:num`;`p:int64`;`cache:int64`;`used:num`;`tag:num`;`a:num`;`b:num`;`r:int32`] 1 THEN
  ASM_CASES_TAC `a <= used /\ b <= used` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THENL
   [ALL_TAC; ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT]] THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`cache:int64`;`used:num`;`b:num`;`x:term`;`s1:x86state`]
     HT_CACHE_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `r:int32 = word j` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[CONJUNCT2(CONJUNCT2(CONJUNCT2
    (MATCH_MP HT_PROJECT_U32 (ASSUME `j < 2 EXP 31`))))]) THEN
  REMOVE_THEN "node" (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `name:string` (X_CHOOSE_THEN `ty:type` STRIP_ASSUME_TAC)))) THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`cache:int64`;`used:num`;`a:num`;`f:term`;`s1:x86state`]
     HT_CACHE_READ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_APP)
     [`pc:num`;`p:int64`;`cache:int64`;`masks:int64`;`a:num`;`i:num`;`j:num`;
      `ht_proj_mask (ht_named_id named) (ht_localize f [])`;
      `ht_proj_mask (ht_named_id named) (ht_localize x [])`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;
       ht_localize;ht_proj_mask;HT_MERGE_ZX] THEN
    CONJ_TAC THENL [MATCH_ACCEPT_TAC HT_MOUTPUT_SAME;ALL_TAC] THEN
    REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`2`;`i:num`;`j:num`] THEN
    ASM_REWRITE_TAC[ht_lshape] THEN ARITH_TAC;
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`;`ts:int64 list`;`wire:int64`;`a:num`;`name:string`;`ty:type`;
      `s1:x86state`] HT_BINDER_KEY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HT_STORAGE;ht_key_reads];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `key:int64` (X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dag] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_site;fst HT_MPROJECT_EXEC;ALL]
      o check (fun th -> fst(strip_comb(concl th)) = `ht_project_site`)) THEN
    ASSUME_TAC(ARITH_RULE `~(3=2)`) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
      [ht_close_changes;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads] HT_PROJECT_BIND)
     [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`word used:int64`;`target:int64`;`h:int64`;`k:int64`;`wire:int64`;
      `a:num`;`j:num`;`key:int64`;`name:string`;`ty:type`;`x:term`;`z:num`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
