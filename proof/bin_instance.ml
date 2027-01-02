(* The complete instance constructor has a single ordinary call
   interface. The input need only supply a live pattern and an initial
   builder state. No hypothesis about comparison answers is required. *)
needs "../../proof/bin_instance_run.ml";;

let HT_BIN_INSTANCE = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
    n p g b i.
    ht_bi_space pc stack nodes nt ctx ctl work base tmp /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bb_atomic leaf /\ ht_bin_live 1 n p i
    ==> ensures x86
      (\s. ht_bi_fixed pc stack ra ctx work base tmp s /\
           read RIP s = word pc /\ read RSP s = stack /\
           C_ARGUMENTS [nodes;nt;ctx;word_zx i;ctl;work] s /\
           ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
             (\t. T) n p g b [] s)
      (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           ht_bi_result nodes nt ctx ctl work refs hints st mask es bits table limit leaf var n p g b i t)
      (ht_bin_preserve (ht_bi_writes stack nodes nt ctx ctl work base tmp))`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM ht_bi_post] THEN CONV_TAC (LAND_CONV ETA_CONV) THEN
  HT_BIN_HAVE HT_BI_AREAS THEN HT_BIN_HAVE HT_BI_QUIET THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`ctx:int64`;
    `word_zx (i:int32):int64`;`ctl:int64`;`work:int64`] HT_BI_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ht_mt_reg `ht_bi_fixed` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bi_fixed]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `e:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BI_START_KEEP)) THEN
  SUBGOAL_THEN `?H. ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\ H e`
    STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work
                    (ht_bi_extra stack base ctx tmp) e` THEN
    ASM_REWRITE_TAC[ht_bi_run] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_BI_FIXED THEN MAP_EVERY EXISTS_TAC
       [`nodes:int64`;`nt:int64`;`ctl:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_BI_FULL THEN EXISTS_TAC `e:x86state` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN SIMP_TAC[ht_bb_caller;ht_bin_preserve];ALL_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bi_initial) HT_BI_RUN) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL ([`nodes:int64`;`nt:int64`;`ctx:int64`;`ctl:int64`;`work:int64`] @ ht_bi_theory @
    [`\s:x86state. T`;`H:x86state->bool`] @ ht_bb_np @ ht_bb_gb @
    [`[]:(int32#int32)list`;`s:x86state`;`e:x86state`;`[(word_sub stack (word 48):int64,40)]`])
    HT_BI_SAME) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;
