(* The fast walk can return two for many reasons. This path can only
   turn two into success by retrieving a current assignment and proving
   its locally nameless projection equal to the candidate. *)
needs "../../proof/bin_leaf_state.ml";;

let ht_lf_called = new_definition
 `ht_lf_called stack pc r (s:x86state) <=>
    read RSP s = word_sub stack (word 40) /\ read RIP s = word(pc+138) /\ read RAX s = r`;;

let HT_LF_RECHECK = prove
 (`!pc stack nodes nt base ctx work es bits table limit leaf n p g var s
    st mask c i j t goal.
    ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g c /\
    ht_mm_mem ctx st mask c t /\ ht_lf_saved stack nodes nt base i j t /\
    read RIP t = word(pc+74) /\ read RSP t = word_sub stack (word 40) /\ read RAX t = word 2 /\
    (!u. ht_bin_preserve (ht_lf_writes stack ctx work) s u /\
         (ht_lf_called stack pc (word 0) u \/
          ht_lf_called stack pc (word 1) u /\ ht_mm_mem ctx st mask c u /\
          ht_mb_match bits mask g c (g i) (g j))
         ==> eventually x86 goal u)
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_lf_context `t:x86state` THEN
  SUBGOAL_THEN `val (i:int32) < 134217728` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];ALL_TAC] THEN
  HT_BIN_HAVE HT_LF_CELL THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;
    `i:int32`;`j:int32`;`ctx:int64`;`work:int64`;`st:int32`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 0)) t`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 4)) t`] HT_LF_RETRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ret") (ASSUME_TAC o MATCH_MP HT_LF_RETRY_KEEP)) THEN
  ht_lf_next `t:x86state` `u:x86state` THEN
  ASM_CASES_TAC `ht_mb_map c i = word 0` THENL
   [REMOVE_THEN "ret" MP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_lf_called];ALL_TAC] THEN
  REMOVE_THEN "ret" MP_TAC THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_LF_PRESENT THEN ht_lf_book `t:x86state` `u:x86state` THEN ht_lf_parts `u:x86state` THEN
  MP_TAC (SPECL ([`pc+749`;`word_sub stack (word 48):int64`;`word(pc+138):int64`;
    `nodes:int64`;`nt:int64`;`ht_mb_map c i`;`j:int32`;`work:int64`] @ ht_lf_theory) HT_BIN_ALPHA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "alpha"))) ASSUME_TAC) THEN
  ht_lf_next `u:x86state` `w:x86state` THEN ht_lf_book `u:x86state` `w:x86state` THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REMOVE_THEN "alpha" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[ht_lf_called] THEN
  ASM_REWRITE_TAC ht_lf_rules THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
  HT_BIN_HAVE HT_MB_VALUE THEN ASM_REWRITE_TAC[]);;

let ht_lf_result = new_definition
 `ht_lf_result ctx st es bits mask live g b i j (r:int64) u <=>
    r = word 0 \/ r = word 1 /\
    ?c. ht_mb_extends b c /\ ht_mb_valid es bits mask live g c /\ ht_mm_mem ctx st mask c u /\
        ht_mb_match bits mask g c (g i) (g j)`;;

let HT_LF_RESULT = prove
 (`!ctx st es bits mask live g b i j r t u.
    ht_lf_result ctx st es bits mask live g b i j r t /\ ht_bin_preserve [] t u
    ==> ht_lf_result ctx st es bits mask live g b i j r u`,
  REWRITE_TAC[ht_lf_result] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`t:x86state`] THEN
  ASM_REWRITE_TAC[ALL]);;

let HT_LF_DIRECT = prove
 (`!pc stack ctx work s st es bits mask live g b i j r t goal.
    bytes_loaded t (word pc) ht_bin_leaf_mc /\
    ht_bin_preserve (ht_lf_writes stack ctx work) s t /\
    read RIP t = word(pc+74) /\ read RSP t = word_sub stack (word 40) /\ read RAX t = r /\
    ht_lf_result ctx st es bits mask live g b i j r t /\
    (!u. ht_bin_preserve (ht_lf_writes stack ctx work) s u /\
         ht_lf_called stack pc (read RAX u) u /\
         ht_lf_result ctx st es bits mask live g b i j (read RAX u) u
         ==> eventually x86 goal u)
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`word_sub stack (word 40):int64`;`r:int64`] HT_LF_SUCCESS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_lf_result];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_LF_FLAG_KEEP)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN HT_BIN_HAVE HT_LF_RESULT THEN
  ASM_REWRITE_TAC[ht_lf_called] THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
  EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
