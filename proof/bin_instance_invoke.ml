(* The same call instruction starts a fresh traversal and re-enters
   a suspended one. Both cases preserve the current logical state. *)
needs "../../proof/bin_instance_context.ml";;

let ht_bi_args = [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`nt:int64`;`ctx:int64`;
    `ctl:int64`;`work:int64`;`base:int64`;`tmp:int64`;`e:x86state`;`H:x86state->bool`];;
let ht_bi_theory =
   [`refs:int64#int64`;`hints:int64#int64`;`st:int32`;`mask:int64`;
    `es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;
    `limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
    `var:string->ht_plain_type->int32`];;
let ht_bi_pop = `[(word_sub stack (word 56):int64,8)]`;;
let ht_bi_ask = `[(word_sub stack (word 8):int64,8);(word_sub stack (word 56),8)]`;;
let ht_bi_scratch = `ht_gg_writes (word_sub stack (word 56)) base ctx tmp`;;
let ht_bi_nil = `[]:(int64#num)list`;;

let ht_bi_layout =
  ht_mt_reg `ht_bi_run` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bi_run]) THEN
  HT_BIN_HAVE HT_BI_AREAS THEN HT_BIN_HAVE HT_BI_QUIET;;

let ht_bi_at t =
  MP_TAC (SPECL (ht_bi_args @ [t]) HT_BI_READ) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ht_bi_fixed] THEN STRIP_TAC];;

let ht_bi_hold t =
  FIRST_ASSUM (fun th ->
    let h,args = strip_comb(concl th) in
    if h = `ht_bb_hold` && last args = t then
      STRIP_ASSUME_TAC(REWRITE_RULE[ht_bb_hold;ht_bb_data] th)
    else failwith "ht_bi_hold");;

let ht_bi_step_frame s t ws =
  MP_TAC (SPECL (ht_bi_args @ [s;t;ws]) HT_BI_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_bi_extra;ALL] THEN MESON_TAC[];DISCH_TAC];;

let ht_bi_same s t ws =
  MP_TAC (SPECL ([`nodes:int64`;`nt:int64`;`ctx:int64`;`ctl:int64`;`work:int64`] @
    ht_bi_theory @ [`H:x86state->bool`;`H:x86state->bool`] @ ht_bb_args @ [s;t;ws]) HT_BI_SAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ht_bi_quiet;ALLPAIRS;ALL];STRIP_TAC];;

let HT_BI_INVOKE = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b path (i:int32) s goal.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    read RIP s = word(pc+11) /\ read RSP s = word_sub stack (word 48) /\
    C_ARGUMENTS [nodes;nt;ctx;word_zx i;ctl;work] s /\
    (!t. ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path t /\
         ht_bb_entry (pc+108) (word_sub stack (word 56)) (word(pc+16)) nodes nt ctx ctl work i t /\
         read (memory :> bytes32 (word_add ctl (word 52))) t =
         read (memory :> bytes32 (word_add ctl (word 52))) s ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bi_layout THEN
  ht_bi_hold `s:x86state` THEN ht_bi_at `s:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`ctx:int64`;
    `word_zx (i:int32):int64`;`ctl:int64`;`work:int64`] HT_BI_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BI_CALL_KEEP)) THEN
  ht_bi_step_frame `s:x86state` `t:x86state` ht_bi_pop THEN
  ht_bi_same `s:x86state` `t:x86state` ht_bi_pop THEN ht_bi_at `t:x86state` THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ht_bb_entry;HT_BI_PARTS]);;

let HT_BI_REENTER = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b path (j:int32) s goal.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    read RIP s = word(pc+61) /\ read RSP s = word_sub stack (word 48) /\ read RAX s = word 1 /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word_zx j /\
    read (memory :> bytes32 (word_add ctl (word 52))) s = word(LENGTH path) /\
    (!t. ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path t /\
         ht_bb_entry (pc+108) (word_sub stack (word 56)) (word(pc+16))
            nodes nt ctx ctl work (ht_seek_mark j) t /\
         read (memory :> bytes32 (word_add ctl (word 52))) t = word(LENGTH path)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bi_hold `s:x86state` THEN ht_bi_at `s:x86state` THEN
  HT_BIN_CHAIN_TAC (SPEC_ALL HT_BI_RESUME) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BI_RESUME_KEEP)) THEN
  ht_bi_step_frame `s:x86state` `u:x86state` ht_bi_nil THEN
  ASSUME_TAC (prove(`ht_bi_quiet nodes nt ctl work []`,REWRITE_TAC[ht_bi_quiet;ALLPAIRS;ALL])) THEN
  ht_bi_same `s:x86state` `u:x86state` ht_bi_nil THEN
  MATCH_MP_TAC(SPECL (ht_bi_args @ ht_bi_theory @ ht_bb_args @
     [`ht_seek_mark j`;`u:x86state`;`goal:x86state->bool`]) HT_BI_INVOKE) THEN
  ASM_REWRITE_TAC[]);;

let HT_BI_ASK = prove
 (`!pc stack ra nodes nt ctx ctl work base tmp e H refs hints st mask es bits table limit leaf var
    n p g b path (i:int32) (j:int32) s goal.
    ht_bi_run pc stack ra nodes nt ctx ctl work base tmp e H /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    ht_bb_exit (word_sub stack (word 56)) (word(pc+16)) (word_join i j) s /\
    read (memory :> bytes32 (word_add ctl (word 52))) s = word(LENGTH path) /\ ht_bin_live 1 n p i /\
    (!t. ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path t /\
         read RIP t = word(pc+790) /\ read RSP t = word_sub stack (word 56) /\
         read (memory :> bytes64 (word_sub stack (word 56))) t = word(pc+61) /\
         read (memory :> bytes64 (word_sub stack (word 8))) t = word_zx j /\
         read (memory :> bytes32 (word_add ctl (word 52))) t = word(LENGTH path) /\
         C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;base] t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bi_layout THEN
  ht_bi_hold `s:x86state` THEN ht_bi_at `s:x86state` THEN
  MP_TAC (SPEC_ALL HT_BI_REQUEST) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_bin_live 1 n p i` THEN REWRITE_TAC[ht_bin_live] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN
    ASM_ARITH_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ht_mt_reg `ht_bb_exit` (STRIP_ASSUME_TAC o REWRITE_RULE(ht_bb_exit::ht_bi_rules)) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BI_REQUEST_KEEP)) THEN
  ht_bi_step_frame `s:x86state` `t:x86state` ht_bi_ask THEN
  ht_bi_same `s:x86state` `t:x86state` ht_bi_ask THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
