(* The private builder entry has exactly one service provider, the
   embedded comparison dispatcher. Both failure paths return zero. *)
needs "../../proof/bin_instance_return.ml";;

let ht_bi_initial = ht_bb_np @ ht_bb_gb @ [`i:int32`;`s:x86state`];;
let ht_bi_goal =
 `ht_bi_post stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
             n p g b i s`;;
let ht_bi_fail u =
  MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bi_initial @ [u]) HT_BI_ZERO) THEN
  ASM_REWRITE_TAC[];;

let HT_BI_RUN = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b i s.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bin_preserve [(word_sub stack (word 48),40)] s e /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bb_atomic leaf /\ ht_bin_live 1 n p i /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b [] e /\
    read RIP e = word(pc+11) /\ read RSP e = word_sub stack (word 48) /\
    C_ARGUMENTS [nodes;nt;ctx;word_zx i;ctl;work] e
    ==> eventually x86
     (ht_bi_post stack ra nodes nt ctx ctl work base tmp refs hints st mask es bits table limit leaf var
                 n p g b i s) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bb_np @ ht_bb_gb @
    [`[]:(int32#int32)list`;`i:int32`;`e:x86state`;ht_bi_goal]) HT_BI_INVOKE) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  ht_bi_layout THEN
  MATCH_MP_TAC(SPECL ([`pc+108`;`word_sub stack (word 56):int64`;`word(pc+16):int64`;
    `nodes:int64`;`nt:int64`;`ctx:int64`;`ctl:int64`;`work:int64`] @ ht_bi_theory @
    [`ht_bi_extra stack base ctx tmp`;`e:x86state`;
     `ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H`] @
     ht_bb_np @ ht_bb_gb @ [`i:int32`;`t:x86state`;ht_bi_goal]) HT_BIN_BUILD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ht_mt_reg `ht_bi_run` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bi_run]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ [ht_bi_goal]) HT_BI_SERVICE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN ht_bi_fail `u:x86state`;
    REWRITE_TAC(ht_bb_rejected::ht_bb_exit::ht_bi_rules) THEN X_GEN_TAC `u:x86state` THEN
    STRIP_TAC THEN ht_bi_fail `u:x86state` THEN
    ht_mt_reg `ht_bi_run` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bi_run]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bi_initial) HT_BI_SUCCESS) THEN
    ASM_REWRITE_TAC[]]);;
