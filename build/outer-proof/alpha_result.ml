(* The successful comparison is equivalent to ACONV in both directions. *)
needs "../outer-proof/alpha.ml";;

let ht_alpha_result = new_definition
 `ht_alpha_result p cap base tbl masks cache wire named types ts nodes used t u result s <=>
    result = word 0:int64 \/
    result = word(if ACONV t u then 1 else 2) /\
    ?ns ws r. ht_project_live p cap base tbl masks cache wire named types ts ns ws r s /\
              used <= r /\ r <= LENGTH ts /\ (!i x. nodes i x ==> ns i x)`;;

let ht_alpha_value = new_definition
 `ht_alpha_value cache low s =
    if read RAX s = word 0 then word 0:int64
    else if word_zx (read RAX s) =
        read (memory :> bytes32 (word_add cache (word(4*low)))) s
         then word 1 else word 2`;;

let ht_alpha_value_spec =
 `!p cap base tbl masks cache wire named types ts nodes used low high t u s.
    cap < 2 EXP 31 /\ used <= LENGTH ts /\ high <= LENGTH ts /\
    0 < low /\ low <= high /\ named low t /\
    ht_project_result p cap base tbl masks cache wire named types ts nodes used high u s
    ==> (~(read RAX s = word 0) ==>
         read (memory :> bytes64 (word_add p (word 40))) s = cache) /\
        ht_alpha_result p cap base tbl masks cache wire named types ts nodes used t u
                        (ht_alpha_value cache low s) s`;;


let HT_ALPHA_VALUE = prove
 (ht_alpha_value_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_project_result] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ht_alpha_value;ht_alpha_result];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_live] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_project_live`)) THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;`ns:num->ht_local->bool`;
      `ws:int64 list`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `cache:int64`;`MAX used high`;`low:num`;`t:term`;`s:x86state`] HT_CACHE_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mstore;ht_dictionary] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_mstore`)) THEN
  MP_TAC(ISPECL [`ht_lkey named types`;`ns:num->ht_local->bool`;`ws:int64 list`;
    `val(read RAX s)`;`ht_localize u []`] HT_GRAPH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(read RAX s = word 0) /\ val(read RAX s) < 2 EXP 32 /\
                j < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_zx (read RAX s):int32 = word j <=> ACONV t u` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN REWRITE_TAC[VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `ns:num->ht_local->bool`;`ws:int64 list`;`j:num`;`val(read RAX s)`;
      `t:term`;`u:term`] HT_LGRAPH_ALPHA) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_alpha_value;ht_alpha_result] THEN
  DISJ2_TAC THEN CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ns:num->ht_local->bool`;`ws:int64 list`;`MAX used high`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_ALPHA_TAIL_FRAME = prove
 (`!s v. (MAYCHANGE [RIP;RSP;RAX;RCX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s v
       ==> read memory v = read memory s`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN HT_READ_FRAME_TAC);;

let ht_alpha_end_spec =
 `!pc stack ra p cap base tbl masks cache wire named types ts nodes used low high t u.
    cap < 2 EXP 31 /\ used <= LENGTH ts /\ high <= LENGTH ts /\ low < 2 EXP 31 /\
    0 < low /\ low <= high /\ named low t
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_alpha_mc /\ read RIP s = word(pc+22) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word low /\
          read RDI s = p /\
          ht_project_result p cap base tbl masks cache wire named types ts nodes used high u s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_alpha_result p cap base tbl masks cache wire named types ts nodes used t u
                          (read RAX s) s)
     (MAYCHANGE [RIP;RSP;RAX;RCX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_ALPHA_END = prove
 (ht_alpha_end_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL HT_ALPHA_VALUE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`cache:int64`;`low:num`;
      `read (memory :> bytes32 (word_add cache (word(4*low)))) s`;`read RAX s`] HT_ALPHA_TAIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC th THEN ASSUME_TAC (MATCH_MP HT_ALPHA_TAIL_FRAME th))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_alpha_result p cap base tbl masks cache wire named types ts nodes used t u
                 (ht_alpha_value cache low s) s` THEN
  ASM_REWRITE_TAC[ht_alpha_result;ht_alpha_value;ht_project_live;ht_mstore;ht_dictionary;
                  ht_mmasks;HT_STORAGE;ht_key_reads;ht_heads;ht_cache;READ_COMPONENT_COMPOSE]);;
