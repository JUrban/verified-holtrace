(* The service is universal in the current graph, assignment and path.
   A failed comparison has no continuation back into the traversal. *)
needs "../../proof/bin_instance_invoke.ml";;

let ht_bi_walk_spec =
 `!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b path (i:int32) (j:int32) t goal.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path t /\
    read RIP t = word(pc+790) /\ read RSP t = word_sub stack (word 56) /\
    read (memory :> bytes64 (word_sub stack (word 56))) t = word(pc+61) /\
    read (memory :> bytes64 (word_sub stack (word 8))) t = word_zx j /\
    read (memory :> bytes32 (word_add ctl (word 52))) t = word(LENGTH path) /\
    C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;base] t /\
    (!u. H u /\ read RIP u = word(pc+61) /\ read RSP u = word_sub stack (word 48) /\
         read RAX u = word 0 ==> eventually x86 goal u) /\
    (!c u. ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g c path u /\
           ht_bb_entry (pc+108) (word_sub stack (word 56)) (word(pc+16))
             nodes nt ctx ctl work (ht_seek_mark j) u /\
           read (memory :> bytes32 (word_add ctl (word 52))) u = word(LENGTH path) /\
           ht_mb_extends b c /\ ht_mb_match bits mask g c (g i) (g j)
           ==> eventually x86 goal u)
    ==> eventually x86 goal t`;;

let HT_BI_WALK = prove
 (ht_bi_walk_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bi_layout THEN
  ht_bi_hold `t:x86state` THEN ht_bi_at `t:x86state` THEN
  MP_TAC(SPECL ([`pc+790`;`word_sub stack (word 56):int64`;`word(pc+61):int64`;
    `nodes:int64`;`nt:int64`;`ctx:int64`;`i:int32`;`j:int32`;`base:int64`;`tmp:int64`;
    `st:int32`;`mask:int64`;`b:ht_match_book`] @ ht_lf_theory) HT_BIN_WALK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[HT_BI_PARTS];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC ht_bi_rules THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "answer"))) ASSUME_TAC) THEN
  ht_bi_step_frame `t:x86state` `u:x86state` ht_bi_scratch THEN
  REMOVE_THEN "answer" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_result]) THENL
   [FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `u:x86state`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL ([`nodes:int64`;`nt:int64`;`ctx:int64`;`ctl:int64`;`work:int64`] @
    ht_bi_theory @ [`H:x86state->bool`;`H:x86state->bool`] @ ht_bb_np @ ht_bb_gb @
      [`c:ht_match_book`;ht_mt_path_arg;`t:x86state`;`u:x86state`;ht_bi_scratch]) HT_BI_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bb_np @
     [`g:int32->ht_plain_tm`;`c:ht_match_book`;ht_mt_path_arg;
      `j:int32`;`u:x86state`;`goal:x86state->bool`]) HT_BI_REENTER) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `c:ht_match_book`) THEN ASM_REWRITE_TAC[]);;

let HT_BI_SERVICE = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var goal.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\
    (!u. H u /\ read RIP u = word(pc+61) /\ read RSP u = word_sub stack (word 48) /\
         read RAX u = word 0 ==> eventually x86 goal u)
    ==> ht_bb_service (pc+108) (word_sub stack (word 56)) (word(pc+16)) nodes nt ctx ctl work
        (ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H)
        bits mask goal`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_bb_service] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL (ht_bi_args @ ht_bi_theory @ ht_bb_args @
     [`i:int32`;`j:int32`;`t:x86state`;`goal:x86state->bool`]) HT_BI_ASK) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL (ht_bi_args @ ht_bi_theory @ ht_bb_args @
     [`i:int32`;`j:int32`;`v:x86state`;`goal:x86state->bool`]) HT_BI_WALK) THEN
  ASM_REWRITE_TAC[]);;
