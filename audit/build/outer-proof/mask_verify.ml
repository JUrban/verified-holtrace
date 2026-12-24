(* Induct on the stack budget. The fuel word may only force failure. *)
needs "../outer-proof/mask_body.ml";;

let ht_mclose_read_spec =
 `!named types nodes ks p cap base tbl masks i t s.
    ht_mstore named types nodes ks p cap base tbl masks s /\ nodes i t /\ cap < 2 EXP 31
    ==> 0 < i /\ i <= cap /\ val(word i:int64) = i /\ ht_codes nodes /\
        read (memory :> bytes32 (word_add masks (word(4*i)))) s =
           ht_proj_mask (ht_named_id named) t /\
        ?key. read (memory :> bytes64 (ht_key_addr base (word i))) s = key /\
              ht_lkey named types nodes key t`;;

let ht_mclose_induction_spec =
 `!n. (!m. n = SUC m ==> ht_mclosing m) ==> ht_mclosing n`;;


let HT_MCLOSE_READ = prove
 (ht_mclose_read_spec,
  REWRITE_TAC[ht_mstore;ht_dictionary] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < i /\ i <= LENGTH(ks:int64 list)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (INST_TYPE [`:ht_local`,`:A`] HT_GRAPH_BOUND) THEN
    MAP_EVERY EXISTS_TAC [`ht_lkey named types`;`nodes:num->ht_local->bool`;`t:ht_local`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph]);
    MATCH_MP_TAC HT_MMASK_READ THEN MAP_EVERY EXISTS_TAC
      [`types:num->type->bool`;`nodes:num->ht_local->bool`;`ks:int64 list`] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `read (memory :> bytes64 (ht_key_addr base (word i))) (s:x86state)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HT_GRAPH_FETCH THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`word i:int64`;`base:int64`;`s:x86state`] THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_STORAGE_READS) THEN ASM_REWRITE_TAC[]]);;

let HT_MCLOSE_INDUCTION = prove
 (ht_mclose_induction_spec,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "ih") THEN
  ONCE_REWRITE_TAC[ht_mclosing] THEN
  REWRITE_TAC[ht_close_changes;ht_close_regs;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mclose_place;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `48*n+16`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`i:num`;`t:ht_local`;`s0:x86state`] HT_MCLOSE_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add p (word 64),8) (ht_key_addr base (word i),8)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[HT_KEY_ADDR] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?fuel. read (memory :> bytes64 (word_add p (word 64))) s0 = fuel`
    (X_CHOOSE_TAC `fuel:int64`) THENL [MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
    REWRITE_RULE[ht_close_frame] HT_MCLOSE_INSPECT)
   [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`word i:int64`;`word j:int64`;
    `word d:int64`;`word n:int64`;`fuel:int64`;`ht_proj_mask (ht_named_id named) t`;
    `key:int64`;`base:int64`;`masks:int64`] 1 THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`word i:int64`;
    `j:num`;`v:term`;`d:num`;`word n:int64`;`fuel:int64`;`key:int64`;
    `named:num->term->bool`;`types:num->type->bool`;
    `nodes:num->ht_local->bool`;`t:ht_local`;`s1:x86state`] HT_MCLOSE_READY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_mclose_ready;ht_close_finish] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_moutput];
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_moutput] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
    ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] THEN MESON_TAC[];
    X86_SUBROUTINE_SIM_TAC
     (ht_mclose_mc,HT_MCLOSE_EXEC,251,ht_lintern_mc,
      REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] HT_MINTERN)
     [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `ht_close v d t`;`read RSI s`;`read RDX s`;
      `pc+251`;`stack:int64`;`ra:int64`] 2 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
     `word_sub s (word 16):int64 =
      word_add (word_sub s (word(48*n+16))) (word(48*n))`]) THEN MONOTONE_MAYCHANGE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?tag a b. read RAX s1 = ht_pack tag a b /\ read R10 s1 = word tag /\
     a < 2 EXP 31 /\ b < 2 EXP 31 /\
     ((tag = 2 /\ ?f x. t = HApp f x /\ (nodes:num->ht_local->bool) a f /\ nodes b x) \/
      (tag = 3 /\ ?ty x. t = HLam ty x /\ (types:num->type->bool) a ty /\ nodes b x))`
    (X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THENL
   [FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`2`;`a:num`;`b:num`] THEN ASM_REWRITE_TAC[ARITH] THEN
      MAP_EVERY EXISTS_TAC [`f:ht_local`;`x:ht_local`] THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`3`;`a:num`;`b:num`] THEN ASM_REWRITE_TAC[ARITH] THEN
      MAP_EVERY EXISTS_TAC [`ty:type`;`x:ht_local`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_lkey named types nodes (ht_pack tag a b) t` ASSUME_TAC THENL
   [REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
    UNDISCH_TAC `(tag = 2 /\ ?f x. t = HApp f x /\ (nodes:num->ht_local->bool) a f /\ nodes b x) \/
      (tag = 3 /\ ?ty x. t = HLam ty x /\ (types:num->type->bool) a ty /\ nodes b x)` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ht_lshape;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_TAC `m:num`) THENL
   [MP_TAC(SPEC `n:num` num_CASES) THEN STRIP_TAC THENL
     [UNDISCH_TAC `~(word n:int64 = word 0)` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun th -> ASSUME_TAC(MP (SPEC `m:num` th) (ASSUME `n = SUC m`))) THEN
  UNDISCH_THEN `n = SUC m` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN SUBST1_TAC th) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
    REWRITE_RULE[ht_close_regs;ht_close_changes;ht_mstore;ht_dictionary;
      ht_mmasks;HT_STORAGE;ht_heads]
      (MATCH_MP (SPEC `m:num` HT_MCLOSE_BODY) (ASSUME `ht_mclosing m`)))
   [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`j:num`;`v:term`;`d:num`;`tag:num`;`a:num`;`b:num`;`t:ht_local`;`i:num`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MCLOSING = prove
 (`!n. ht_mclosing n`,
  INDUCT_TAC THEN MATCH_MP_TAC HT_MCLOSE_INDUCTION THEN
  REWRITE_TAC[NOT_SUC;SUC_INJ] THEN ASM_MESON_TAC[]);;

let HT_MCLOSE_SUBROUTINE = REWRITE_RULE[ht_mclosing] HT_MCLOSING;;
