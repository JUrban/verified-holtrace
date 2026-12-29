(* Step of the projection loop in the isolated direct-append build.
   The prefix invariant survives closure, then grows at publication. *)
needs "../outer-proof/project_prepare.ml";;

let ht_project_layout = new_definition
 `ht_project_layout pc stack p cap base tbl masks cache wire limit <=>
    ht_project_site pc stack p cap base tbl masks /\ limit < 2 EXP 31 /\
    nonoverlapping (cache,4*(limit+1)) (wire,16*limit) /\
    ALLPAIRS nonoverlapping [(cache,4*(limit+1));(wire,16*limit)]
     [(word pc,LENGTH ht_mproject_mc);(word_sub stack (word 3145752),3145752);(p,72);
      (masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]`;;

let ht_project_live = new_definition
 `ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s <=>
    read (memory :> bytes64 (word_add p (word 40))) s = cache /\
    read (memory :> bytes64 (word_add p (word 48))) s = word used /\
    read (memory :> bytes64 (word_add p (word 56))) s = wire /\
    ht_key_reads ts wire s /\ ht_cache named nodes cache used s /\
    ht_plain_prefix named nodes used /\
    ht_mstore named types nodes ks p cap base tbl masks s`;;

let ht_project_changes = new_definition
 `ht_project_changes stack p cap base tbl masks cache limit =
    ht_close_changes stack p cap base tbl masks 3145752 ,,
    MAYCHANGE [memory :> bytes64 (word_add p (word 48))] ,,
    MAYCHANGE [memory :> bytes(cache,4*(limit+1))]`;;

let ht_project_step_spec =
 `!pc stack p cap base tbl masks names named types nodes ks used target h k wire ts cache limit t.
    ht_project_layout pc stack p cap base tbl masks cache wire limit /\
    ht_dag names types named ts /\ LENGTH ts <= limit /\ used < LENGTH ts /\
    named (SUC used) t
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+21) /\
          read RSP s = stack /\ read RDI s = p /\
          read RBX s = word used /\ read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          ht_project_live p cap base tbl masks cache wire named types ts nodes ks used s)
     (\s. read RSP s = stack /\ read RDI s = p /\
          read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          (read RIP s = word(pc+326) /\ read RAX s = word 0 \/
           read RIP s = word(pc+12) /\ read RBX s = word(SUC used) /\
           ?ns ws. ht_project_live p cap base tbl masks cache wire named types ts ns ws (SUC used) s /\
                   (!i u. nodes i u ==> ns i u)))
     (ht_project_changes stack p cap base tbl masks cache limit)`;;


let HT_MPLAIN_KEEP = prove
 (`!named nodes ns used.
    ht_plain_prefix named nodes used /\
    (!j u. ns j u /\ ht_plain_local u ==> ?i. nodes i u)
    ==> ht_plain_prefix named ns used`,
  REWRITE_TAC[ht_plain_prefix] THEN MESON_TAC[]);;

let HT_PROJECT_ID = prove
 (`!named types nodes ns t p cap base tbl masks s used.
    ht_plain_prefix named nodes used /\ named (SUC used) t /\
    (!j u. ns j u /\ ht_plain_local u ==> ?i. nodes i u) /\
    cap < 2 EXP 31 /\ (!j u. nodes j u ==> ns j u) /\
    ht_moutput named types ns (ht_localize t []) p cap base tbl masks s
    ==> ?i. i < 2 EXP 31 /\ read RAX s = word i /\
            (i = 0 \/ ?graph ws. ht_mstore named types graph ws p cap base tbl masks s /\
                                 graph i (ht_localize t []) /\
                                 ht_plain_prefix named graph (SUC used) /\
                                 (!j u. nodes j u ==> graph j u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_moutput named types nodes (ht_localize t []) p cap base tbl masks s`
   MP_TAC THENL
   [MATCH_MP_TAC HT_MOUTPUT_EXTEND THEN EXISTS_TAC `ns:num->ht_local->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ht_moutput] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  EXISTS_TAC `val(read RAX s)` THEN REWRITE_TAC[WORD_VAL] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `ns':num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`val(read RAX s)`;`ht_localize t []`;
      `s:x86state`] HT_MCLOSE_READ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ns':num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MOUTPUT_PLAIN THEN
    MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`t:term`] THEN ASM_REWRITE_TAC[]]);;


let HT_PROJECT_STEP = prove
 (ht_project_step_spec,
  REWRITE_TAC[ht_project_changes;ht_close_changes;ht_project_live;ht_project_layout;
      fst HT_MPROJECT_EXEC;ALLPAIRS;ALL;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_site;ht_mclose_place;
     fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_site`)) THEN
  SUBGOAL_THEN `SUC used < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dag] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,REWRITE_RULE
    [ht_close_changes;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache]
    HT_PROJECT_PREPARE)
   [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `names:num->string->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`target:int64`;
    `h:int64`;`k:int64`;`wire:int64`;`ts:int64 list`;`cache:int64`;`t:term`] 1 THEN
  UNDISCH_TAC `ht_project_staged pc p cap base tbl masks named types nodes t s1` THEN
  REWRITE_TAC[ht_project_staged] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_plain_prefix named ns used` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MPLAIN_KEEP THEN EXISTS_TAC `nodes:num->ht_local->bool` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,
    REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads] HT_MEMIT)
   [`pc:num`;`stack:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`ns:num->ht_local->bool`;
    `ks':int64 list`;`used:num`;`read RSI s`;`t:term`;`read RDX s`] 2 THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ns:num->ht_local->bool`;`t:term`;`p:int64`;`cap:num`;
      `base:int64`;`tbl:int64`;`masks:int64`;`s2:x86state`;`used:num`] HT_PROJECT_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "newid")))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 8):int64 = word_add (word_sub s (word 3145752)) (word 3145744)`;
    WORD_RULE `word_sub s (word 24):int64 = word_add (word_sub s (word 3145752)) (word 3145728)`]) THEN
  SUBGOAL_THEN `(read RAX s2 = word 0 <=> i = 0)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN
    ASM_SIMP_TAC[VAL_WORD_0;VAL_WORD;DIMINDEX_64;MOD_LT;
                 ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 64`];ALL_TAC] THEN
  REMOVE_THEN "newid" (DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list` STRIP_ASSUME_TAC))) THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_PUBLISH)
     [`pc:num`;`p:int64`;`cache:int64`;`used:num`;`0`] 3 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(i=0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `g:num->ht_local->bool`;`ws:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`i:num`;`ht_localize t []`;
      `s2:x86state`] HT_MCLOSE_READ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_PUBLISH)
   [`pc:num`;`p:int64`;`cache:int64`;`used:num`;`i:num`] 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`g:num->ht_local->bool`;`ws:int64 list`] THEN
  ASM_REWRITE_TAC[GSYM ht_cache] THEN
  MATCH_MP_TAC HT_CACHE_PUBLISH THEN MAP_EVERY EXISTS_TAC [`t:term`;`i:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CACHE_EXTEND THEN
  EXISTS_TAC `nodes:num->ht_local->bool` THEN ASM_REWRITE_TAC[ht_cache]);;
