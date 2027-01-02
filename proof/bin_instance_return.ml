(* The result exposes graph growth, assignment growth, the updated
   cursors and the instance guarantee. No external service appears in it. *)
needs "../../proof/bin_instance_service.ml";;

let ht_bi_result = new_definition
 `ht_bi_result nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               n p g b i t <=>
    read RAX t = word 0 \/
    ?n' p' h c j. read RAX t = word_zx j /\ ht_bin_live 1 n' p' j /\
      ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
        (\s. T) n' p' h c [] t /\
      ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') h /\ ht_mb_extends b c /\
      ht_bb_result es bits mask h c (g i) (h j)`;;

let ht_bi_post = new_definition
 `ht_bi_post stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
             n p g b i s t <=>
    (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
     ht_bi_result nodes nt ctx ctl work refs hints st mask es bits table limit leaf var n p g b i t) /\
    ht_bin_preserve (ht_bi_writes stack nodes nt ctx ctl work base tmp) s t`;;

let HT_BI_RETURN_FRAME = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H s u t.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_preserve [(word_sub stack (word 48),40)] s e /\ H u /\ ht_bin_preserve [] u t
    ==> ht_bin_preserve (ht_bi_writes stack nodes nt ctx ctl work base tmp) s t`,
  REWRITE_TAC[ht_bi_run] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
  EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BI_FULL THEN
  EXISTS_TAC `e:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_BI_ZERO = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b i s u.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_preserve [(word_sub stack (word 48),40)] s e /\
    H u /\ read RSP u = word_sub stack (word 48) /\ read RAX u = word 0 /\
    (read RIP u = word(pc+16) \/ read RIP u = word(pc+61))
    ==> eventually x86
     (ht_bi_post stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
                 n p g b i s) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ht_bi_at `u:x86state` THEN FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (REWRITE_RULE[WORD_ZX_0] (SPECL
     [`pc:num`;`stack:int64`;`ra:int64`;`word 0:int32`] HT_BI_DONE)) THENL
     [ASM_REWRITE_TAC[];X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_BI_DONE_KEEP))];
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_BI_FAIL) THENL
     [ASM_REWRITE_TAC[];X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_BI_FAIL_KEEP))]] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  HT_BIN_HAVE HT_BI_RETURN_FRAME THEN ASM_REWRITE_TAC[ht_bi_post;ht_bi_result]);;

let HT_BI_SUCCESS = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b i s.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_preserve [(word_sub stack (word 48),40)] s e
    ==> ht_bb_built (word_sub stack (word 56)) (word(pc+16))
      (ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H)
      es bits mask n p g b i
      (ht_bi_post stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
                  n p g b i s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(ht_bb_built::ht_bb_exit::ht_bi_rules) THEN
  MAP_EVERY X_GEN_TAC [`n':num`;`p':num`;`h:int32->ht_plain_tm`;`c:ht_match_book`;`j:int32`;
                     `u:x86state`] THEN STRIP_TAC THEN
  ht_bi_hold `u:x86state` THEN ht_bi_at `u:x86state` THEN
  HT_BIN_CHAIN_TAC (SPEC_ALL HT_BI_DONE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_BI_DONE_KEEP)) THEN
  HT_BIN_HAVE HT_BI_RETURN_FRAME THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_bi_post;ht_bi_result] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`n':num`;`p':num`;`h:int32->ht_plain_tm`;`c:ht_match_book`;`j:int32`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL ([`nodes:int64`;`nt:int64`;`ctx:int64`;`ctl:int64`;`work:int64`] @ ht_bi_theory @
    [`H:x86state->bool`;`\s:x86state. T`;`n':num`;`p':num`;`h:int32->ht_plain_tm`;`c:ht_match_book`;
     `[]:(int32#int32)list`;`u:x86state`;`t:x86state`;ht_bi_nil]) HT_BI_SAME) THEN
  ASM_REWRITE_TAC[ht_bi_quiet;ALLPAIRS;ALL] THEN SIMP_TAC[]);;
