(* Dispatch all four named-node tags and justify the inputs of the
   projected dictionary operation. *)
needs "../outer-proof/project_pair.ml";;

let ht_project_key_spec =
 `!names types named ts wire i t s.
    ht_dag names types named ts /\ ht_key_reads ts wire s /\ named (SUC i) t
    ==> ?tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
                  ht_shape names types named t tag a b /\
                  read (memory :> bytes64 (word_add wire (word(16*i)))) s = ht_pack tag a b`;;

let ht_project_atom_spec =
 `!names types named nodes t a b i.
    ht_codes named /\ named i t /\ 0 < i /\ i < 2 EXP 31 /\
    a < 2 EXP 31 /\ b < 2 EXP 31 ==>
    (ht_shape names types named t 0 a b ==>
       ht_lkey named types nodes (ht_pack 0 i 0) (ht_localize t []) /\
       ht_proj_mask (ht_named_id named) (ht_localize t []) =
         word_shl (word 1) (i MOD 32)) /\
    (ht_shape names types named t 1 a b ==>
       ht_lkey named types nodes (ht_pack 1 a b) (ht_localize t []) /\
       ht_proj_mask (ht_named_id named) (ht_localize t []) = word 0)`;;


let HT_PROJECT_KEY = prove
 (ht_project_key_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_dag] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`SUC i`;`t:term`]) THEN
  ASM_REWRITE_TAC[SUC_INJ;ht_key] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KEYS_READ THEN
  EXISTS_TAC `ts:int64 list` THEN
  ASM_MESON_TAC[]);;

let HT_PROJECT_ATOM = prove
 (ht_project_atom_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_named_id named t = i` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_NAMED_ID THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_named_id named t = i` THEN
  UNDISCH_TAC `(named:num->term->bool) i t` THEN
  STRUCT_CASES_TAC (ISPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_shape;ht_localize;ht_find_ref;ht_proj_mask;ht_ref_mask;ARITH] THEN
  DISCH_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`0`;`i:num`;`0`] THEN
    ASM_REWRITE_TAC[ht_lshape;ht_lref_shape] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[];
    REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`1`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[ht_lshape] THEN ASM_ARITH_TAC;
    REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`1`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[ht_lshape] THEN ASM_ARITH_TAC]);;

let ht_project_prepare_spec =
 `!pc stack p cap base tbl masks names named types nodes ks used target h k wire ts cache t.
    ht_project_site pc stack p cap base tbl masks /\
    ht_dag names types named ts /\ SUC used < 2 EXP 31 /\ named (SUC used) t
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+21) /\
          read RSP s = stack /\ read RDI s = p /\
          read RBX s = word used /\ read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          read (memory :> bytes64 (word_add p (word 40))) s = cache /\
          read (memory :> bytes64 (word_add p (word 56))) s = wire /\
          ht_key_reads ts wire s /\ ht_cache named nodes cache used s /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RSP s = stack /\ read RDI s = p /\ read RBX s = word used /\
          read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          ht_project_staged pc p cap base tbl masks named types nodes t s)
     (ht_close_changes stack p cap base tbl masks 3145752)`;;


let HT_PROJECT_PREPARE = prove
 (ht_project_prepare_spec,
  REWRITE_TAC[ht_close_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_site;fst HT_MPROJECT_EXEC;ALL]
    o check (fun th -> fst(strip_comb(concl th)) = `ht_project_site`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dag] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  SUBGOAL_THEN `used < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`;`ts:int64 list`;`wire:int64`;`used:num`;`t:term`;
      `s0:x86state`] HT_PROJECT_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_STORAGE;ht_key_reads];STRIP_TAC] THEN
  MP_TAC(SPECL [`tag:num`;`a:num`;`b:num`] HT_UNPACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`named:num->term->bool`;
      `nodes:num->ht_local->bool`;`t:term`;`a:num`;`b:num`;`SUC used`] HT_PROJECT_ATOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LT_0];STRIP_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_DECODE)
   [`pc:num`;`p:int64`;`wire:int64`;`used:num`;`ht_pack tag a b`;`tag:num`] 1 THEN
  ASM_CASES_TAC `tag = 0` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tag = 0`]) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_VAR)
     [`pc:num`;`used:num`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;HT_MERGE_ZX] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `tag = 1` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tag = 1`;ARITH_RULE `~(1=0)`]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;WORD_ZX_0] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `tag = 2 \/ tag = 3` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(tag = 0)`;ASSUME `~(tag = 1)`]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
    [ht_close_changes;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache]
    HT_PROJECT_PAIR)
   [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `names:num->string->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`target:int64`;
    `h:int64`;`k:int64`;`wire:int64`;`ts:int64 list`;`cache:int64`;
    `tag:num`;`a:num`;`b:num`;`t:term`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
