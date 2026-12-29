(* Dispatch compound nodes using the depth-bounded induction hypothesis. *)
needs "../outer-proof/mask_first.ml";;

let ht_mclose_body_spec =
 `!n. ht_mclosing n ==>
   !pc stack ra rbx0 h ii jj k p cap base tbl masks named types nodes ks j v d tag a b t id.
    ht_mclose_place pc stack p cap base tbl masks (48*SUC n+16) /\
    ht_codes named /\ ht_codes types /\ named j v /\ 0 < j /\ j < 2 EXP 31 /\
    d+SUC n < 2 EXP 31 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    nodes id t /\ id < 2 EXP 31 /\ ht_lkey named types nodes (ht_pack tag a b) t /\
    ((tag = 2 /\ ?f x. t = HApp f x /\ nodes a f /\ nodes b x) \/
     (tag = 3 /\ ?ty x. t = HLam ty x /\ types a ty /\ nodes b x))
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word(pc+84) /\
          read RSP s = stack /\ ht_close_regs rbx0 h ii jj k s /\
          read (memory :> bytes64 stack) s = ra /\
          read RDI s = p /\ read RSI s = word id /\ read RDX s = word j /\ read RCX s = word d /\
          read R8 s = word(SUC n) /\ read RAX s = ht_pack tag a b /\ read R10 s = word tag /\
          ht_mstore named types nodes ks p cap base tbl masks s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_close_regs rbx0 h ii jj k s /\ read RDI s = p /\
          ht_moutput named types nodes (ht_close v d t) p cap base tbl masks s)
     (ht_close_changes stack p cap base tbl masks (48*SUC n+16))`;;


let HT_MCLOSE_BODY = prove
 (ht_mclose_body_spec,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_close_changes;ht_close_regs;SOME_FLAGS;
              ht_mstore;ht_dictionary;ht_mmasks;HT_STORAGE;ht_heads] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `tag = 2 \/ tag = 3` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mclose_place;fst HT_MCLOSE_EXEC;ALLPAIRS;ALL] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `48*SUC n+16`)) THEN
  SUBGOAL_THEN `d+n < 2 EXP 31 /\ SUC d+n < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_morigin named types nodes (ht_close v d t)
      (ht_mslot j id) (ht_pack tag a b)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MORIGIN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,REWRITE_RULE[ht_close_regs;ht_close_saved] HT_MCLOSE_PUSH)
   [`pc:num`;`stack:int64`;`tag:num`;`a:num`;`b:num`;`j:num`;`d:num`;`n:num`;`id:num`;
    `rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`] 1 THEN
  UNDISCH_TAC `(tag = 2 /\ ?f x. t = HApp f x /\ (nodes:num->ht_local->bool) a f /\ nodes b x) \/
     (tag = 3 /\ ?ty x. t = HLam ty x /\ (types:num->type->bool) a ty /\ nodes b x)` THEN
  STRIP_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tag = 2`;ASSUME `t = HApp f x`;ht_close]) THEN
    SUBST1_TAC (ASSUME `t = HApp f x`) THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
      REWRITE_RULE[ht_close_regs;ht_close_saved;ht_close_changes;ht_mstore;ht_dictionary;
        ht_mmasks;HT_STORAGE;ht_heads]
        (MATCH_MP (SPEC `n:num` HT_MCLOSE_FIRST) (ASSUME `ht_mclosing n`)))
     [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;
      `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`a:num`;`f:ht_local`;`j:num`;`v:term`;`d:num`;`b:num`;`x:ht_local`;`id:num`] 2;
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tag = 3`;ASSUME `t = HLam ty x`;ht_close;ARITH_RULE `~(3 = 2)`]) THEN
    SUBST1_TAC (ASSUME `t = HLam ty x`) THEN
    SUBGOAL_THEN `ht_takes_child named types nodes (HLam ty (ht_close v (SUC d) x))
                   3 a (ht_close v (SUC d) x)` ASSUME_TAC THENL
     [REWRITE_TAC[ht_takes_child;ht_lshape] THEN ASM_SIMP_TAC[];ALL_TAC] THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_mclose_mc,HT_MCLOSE_EXEC,0,ht_mclose_mc,
      REWRITE_RULE[ht_close_regs;ht_close_saved;ht_close_changes;ht_mstore;ht_dictionary;
        ht_mmasks;HT_STORAGE;ht_heads]
        (MATCH_MP (SPEC `n:num` HT_MCLOSE_SECOND) (ASSUME `ht_mclosing n`)))
     [`pc:num`;`stack:int64`;`ra:int64`;`rbx0:int64`;`h:int64`;`ii:int64`;`jj:int64`;`k:int64`;
      `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`b:num`;`x:ht_local`;`j:num`;`v:term`;`SUC d`;`3`;`a:num`;
      `HLam ty (ht_close v (SUC d) x)`;`ht_mslot j id`;`word(SUC d):int64`;
      `word n:int64`;`ht_pack 3 a b`] 2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_close] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 48):int64 =
     word_add (word_sub s (word(48*SUC n+16))) (word(48*n+16))`]) THEN
  MONOTONE_MAYCHANGE_TAC);;
