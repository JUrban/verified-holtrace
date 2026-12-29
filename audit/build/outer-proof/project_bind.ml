(* The outer loop calls close with no ambient binders. On return the
   body ID denotes the locally nameless body under exactly this binder. *)
needs "../outer-proof/project_cache.ml";;

let ht_project_site = new_definition
 `ht_project_site pc stack p cap base tbl masks <=>
    ht_mclose_place pc (stack:int64) p cap base tbl masks 3145752 /\
    ALL (nonoverlapping (word pc,LENGTH ht_mproject_mc))
     [(word_sub stack (word 3145752),3145752);(p,72);(masks,4*(cap+1));
      (base,16*cap);(tbl,8*(2 EXP 28))]`;;

let HT_PROJECT_SITE = prove
 (`!pc stack p cap base tbl masks.
    ht_project_site pc stack p cap base tbl masks ==>
    ht_mclose_place (pc+332) (word_sub stack (word 8)) p cap base tbl masks (48*65536+16)`,
  REWRITE_TAC[ht_project_site;ht_mclose_place;fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;
              ALLPAIRS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_project_staged = new_definition
 `ht_project_staged pc p cap base tbl masks named types nodes t s <=>
    read RIP s = word(pc+326) /\ read RAX s = word 0 \/
    ht_mchoice pc (read RDX s) (read RIP s) /\
    ?ns ks. ht_mstore named types ns ks p cap base tbl masks s /\
            (!j u. nodes j u ==> ns j u) /\
            (!j u. ns j u /\ ht_plain_local u ==> ?i. nodes i u) /\
            ht_lkey named types ns (read RSI s) (ht_localize t []) /\
            word_zx (read RDX s) = ht_proj_mask (ht_named_id named) (ht_localize t [])`;;

let ht_project_bind_spec =
 `!pc stack p cap base tbl masks named types nodes ks used target h k wire a i key x ty u b.
    ht_project_site pc stack p cap base tbl masks /\
    ht_codes named /\ ht_codes types /\ named a (Var x ty) /\ 0 < a /\ a < 2 EXP 31 /\
    nodes i (ht_localize u []) /\ ht_lo31 key = word b /\ b < 2 EXP 31 /\ types b ty
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mproject_mc /\ read RIP s = word(pc+134) /\
          read RSP s = stack /\ read RDI s = p /\ read RSI s = word a /\
          read RAX s = word i /\ read R9 s = wire /\
          read RBX s = used /\ read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          read (memory :> bytes64 (ht_key_addr wire (word a))) s = key /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RSP s = stack /\ read RDI s = p /\ read RBX s = used /\
          read R12 s = target /\ read R14 s = h /\ read R15 s = k /\
          ht_project_staged pc p cap base tbl masks named types nodes (Abs x ty u) s)
     (ht_close_changes stack p cap base tbl masks 3145752)`;;


let HT_PROJECT_BIND = prove
 (ht_project_bind_spec,
  REWRITE_TAC[ht_close_changes;ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads;
              SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_PROJECT_SITE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_site;ht_mclose_place;
   fst HT_MPROJECT_EXEC;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
   check (fun th -> fst(strip_comb(concl th)) = `ht_project_site`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_LAM)
   [`pc:num`;`stack:int64`;`wire:int64`;`word a:int64`;`word i:int64`;`key:int64`] 1 THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,332,ht_mclose_mc,
     REWRITE_RULE[ht_close_regs;ht_close_changes;ht_mstore;ht_dictionary;ht_mmasks;
                  HT_STORAGE;ht_heads] HT_MCLOSE_SUBROUTINE)
   [`65536`;`pc+332`;`word_sub stack (word 8):int64`;`word(pc+171):int64`;
    `used:int64`;`target:int64`;`word b:int64`;`h:int64`;`k:int64`;
    `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
    `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
    `ks:int64 list`;`i:num`;`ht_localize u []`;`a:num`;`Var x ty`;`0`] 2 THEN
  HT_PAIR_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `48*65536+16 = 3145744`;
    ARITH_RULE `8+3145744=3145752`;WORD_RULE
     `word_sub s (word 8):int64 = word_add (word_sub s (word 3145752)) (word 3145744)`]) THEN
  UNDISCH_TAC `ht_moutput named types nodes (ht_close (Var x ty) 0 (ht_localize u []))
                           p cap base tbl masks s2` THEN REWRITE_TAC[ht_moutput] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ns:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list` STRIP_ASSUME_TAC))) THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_LAM_END)
     [`pc:num`;`p:int64`;`masks:int64`;`b:num`;`0`;`word 0:int32`] 3 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. !u. ns j u /\ ht_plain_local u ==> ?i:num. nodes i u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MOUTPUT_CLOSE THEN MAP_EVERY EXISTS_TAC
      [`ht_localize u []`;`i:num`;`Var x ty`;`0`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?j. read RAX s2 = word j /\ ~(j=0) /\ j < 2 EXP 31 /\
       ns j (ht_close (Var x ty) 0 (ht_localize u [])) /\
       read (memory :> bytes32 (word_add masks (word(4*j)))) s2 =
         ht_proj_mask (ht_named_id named) (ht_close (Var x ty) 0 (ht_localize u []))`
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `val(read RAX s2)` THEN
    MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `ns:num->ht_local->bool`;`ws:int64 list`;`p:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`val(read RAX s2)`;`ht_close (Var x ty) 0 (ht_localize u [])`;
      `s2:x86state`] HT_MCLOSE_READ) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mproject_mc,HT_MPROJECT_EXEC,0,ht_mproject_mc,HT_PROJECT_LAM_END)
   [`pc:num`;`p:int64`;`masks:int64`;`b:num`;`j:num`;
    `ht_proj_mask (ht_named_id named) (ht_close (Var x ty) 0 (ht_localize u []))`] 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_project_staged;HT_MCHOICE_INIT] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ns:num->ht_local->bool`;`ws:int64 list`] THEN
  ASM_REWRITE_TAC[ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads;
     HT_LOCAL_BIND;ht_proj_mask;HT_MERGE_ZX] THEN
  REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`3`;`b:num`;`j:num`] THEN
  ASM_REWRITE_TAC[ht_lshape] THEN ARITH_TAC);;
