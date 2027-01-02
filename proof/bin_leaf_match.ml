(* Dispatch a fast result or recheck a prior assignment by alpha comparison. *)
needs "../../proof/bin_leaf_retry.ml";;

let ht_lf_rsp = WORD_RULE
  `word_add (word_sub stack (word 48)) (word 8):int64 = word_sub stack (word 40)`;;

let ht_lf_match_args =
 [`st:int32`;`mask:int64`;`b:ht_match_book`;`i:int32`;`j:int32`];;

let ht_lf_direct r =
  MATCH_MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`work:int64`;`s:x86state`;
    `st:int32`;`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;`mask:int64`;
    `ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;`b:ht_match_book`;`i:int32`;`j:int32`;
    r;`w:x86state`;`goal:x86state->bool`] HT_LF_DIRECT) THEN ASM_REWRITE_TAC[];;

let HT_LF_COMPARE = prove
 (`!pc stack nodes nt base ctx work es bits table limit leaf n p g var s
    st mask b i j t goal.
    ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
    ht_mm_mem ctx st mask b t /\ ht_lf_saved stack nodes nt base i j t /\
    read RIP t = word(pc+32) /\ read RSP t = word_sub stack (word 40) /\ read RAX t = word 1 /\
    (!u. ht_bin_preserve (ht_lf_writes stack ctx work) s u /\
         ht_lf_called stack pc (read RAX u) u /\
         ht_lf_result ctx st es bits mask (ht_bin_live 1 n p) g b i j (read RAX u) u
         ==> eventually x86 goal u)
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_lf_context `t:x86state` THEN
  MP_TAC (SPEC_ALL HT_LF_MATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_LF_MATCH_KEEP)) THEN
  ht_lf_next `t:x86state` `u:x86state` THEN ht_lf_book `t:x86state` `u:x86state` THEN
  ht_lf_saved_tac `t:x86state` `u:x86state` THEN ht_lf_parts `u:x86state` THEN
  MP_TAC (SPECL ([`pc+370`;`word_sub stack (word 48):int64`;`word(pc+74):int64`;
    `nodes:int64`;`nt:int64`;`ctx:int64`;`i:int32`;`j:int32`;`work:int64`;
    `st:int32`;`mask:int64`;`b:ht_match_book`] @ ht_lf_theory) HT_BIN_MATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN REWRITE_TAC[ht_lf_rsp] THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "matched"))) ASSUME_TAC) THEN
  ht_lf_next `u:x86state` `w:x86state` THEN ht_lf_saved_tac `u:x86state` `w:x86state` THEN
  REMOVE_THEN "matched" STRIP_ASSUME_TAC THENL
   [ht_lf_direct `word 0:int64` THEN REWRITE_TAC[ht_lf_result];
    MATCH_MP_TAC (SPECL (ht_lf_args @ ht_lf_theory @ [`s:x86state`;`st:int32`;`mask:int64`;
      `c:ht_match_book`;`i:int32`;`j:int32`;`w:x86state`;`goal:x86state->bool`]) HT_LF_RECHECK) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[ht_lf_called] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_lf_called;ht_lf_result] THEN
    DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[];
    ht_lf_direct `word 1:int64` THEN REWRITE_TAC[ht_lf_result] THEN
    DISJ2_TAC THEN REWRITE_TAC[] THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[]]);;
