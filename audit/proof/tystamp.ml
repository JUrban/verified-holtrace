(* No array of repeated type IDs is needed to compute a stamp. *)
needs "../../proof/tyfun.ml";;

let ht_tystamp_mc = define_assert_from_elf "ht_tystamp_mc" "../tystamp.o"
 ([0x4d;0x85;0xdb;0x74;0x10;0x49;0xff;0xcb;0x4c;0x89;0xf9;0xe8;
   0x06;0x00;0x00;0x00;0x48;0x85;0xc0;0x75;0xeb;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyfun_mc))));;

let HT_TYSTAMP_EXEC = X86_MK_EXEC_RULE ht_tystamp_mc;;
let HT_TYSTAMP_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tystamp_mc ht_tyfun_mc 22;;

let ht_ts_push = new_definition
 `ht_ts_push stack =
    MAYCHANGE [RIP;RSP;R11;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_TS_PUSH_FRAME = prove
 (`!stack s t. ht_ts_push stack s t ==>
    ht_chn_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_ts_push;ht_chn_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TS_PUSH = prove
 (`!pc stack n i j. nonoverlapping (word pc,152) (word_sub stack (word 8),8) /\ SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tystamp_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read R11 s = word(SUC n) /\ read R15 s = word i /\ read RAX s = word j)
     (\s. bytes_loaded s (word pc) ht_tystamp_mc /\
          read RIP s = word(pc+22) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+16) /\
          read RCX s = word i /\ read RAX s = word j /\ read R11 s = word n)
     (ht_ts_push stack)`,
  REWRITE_TAC[ht_ts_push;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0) /\ word_sub (word(SUC n):int64) (word 1) = word n`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;NOT_SUC] THEN REWRITE_TAC[ADD1] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TYSTAMP_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TS_RETURN = prove
 (`!pc stack ra a. ensures x86
     (\s. bytes_loaded s (word pc) ht_tystamp_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RAX s = a /\ read R11 s = word 0)
     (\s. ht_chn_exit stack ra a s)
     ht_chn_pop`,
  REWRITE_TAC[ht_chn_pop;ht_chn_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_TYSTAMP_EXEC (1--3));;

let HT_TS_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_tystamp_mc /\ read RIP s = word(pc+16) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. ht_chn_exit stack ra (word 0) s)
     ht_chn_pop`,
  REWRITE_TAC[ht_chn_pop;ht_chn_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_TYSTAMP_EXEC (1--3));;

let HT_TS_MORE = prove
 (`!pc stack a n. ~(a = word 0) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_tystamp_mc /\ read RIP s = word(pc+16) /\
          read RSP s = stack /\ read RAX s = a /\ read R11 s = word n)
     (\s. read RIP s = word pc /\ read RSP s = stack /\ read RAX s = a /\ read R11 s = word n)
     ht_chn_pop`,
  REWRITE_TAC[ht_chn_pop;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0]) THEN X86_SIM_TAC HT_TYSTAMP_EXEC (1--2));;

let ht_ts_site = new_definition
 `ht_ts_site layout pc stack <=>
    ht_ty_site layout ((pc+22)+20) 110 (word_sub stack (word 8)) /\
    nonoverlapping (word pc,152) (word_sub stack (word 8),8) /\
    ht_known_clear layout [(word_sub stack (word 8),8)] /\
    ALL (nonoverlapping (word pc,152)) (ht_chn_writes layout stack) /\
    ALL (nonoverlapping (stack,8)) (ht_chn_writes layout stack)`;;

let HT_TS_LINK = prove
 (`!layout stack s t u.
    ht_ts_push stack s t /\ ht_tf_frame layout (word_sub stack (word 8)) t u ==>
    ht_chn_frame layout stack s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TS_PUSH_FRAME) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_frame]) THEN
  REWRITE_TAC[ht_chn_frame;ht_chn_regs;ht_chn_writes;ht_protected;ALL] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ht_chn_regs;ALL]) THEN ASM_MESON_TAC[]);;

let ht_ts_input = new_definition
 `ht_ts_input prior old layout us vs pc stack ra n i j s <=>
    bytes_loaded s (word pc) ht_tystamp_mc /\ read RIP s = word pc /\ read RSP s = stack /\
    read (memory :> bytes64 stack) s = ra /\ read RBX s = FST layout /\
    read R11 s = word n /\ read R15 s = word i /\ read RAX s = word j /\
    ht_known prior old layout us vs s`;;

let ht_ts_step_spec =
 `!prior old layout us vs pc stack ra n i j k.
    ht_ts_site layout pc stack /\ SUC n < 2 EXP 64 /\ prior i Bool /\ prior j (ht_stamp k)
    ==> ensures x86
      (ht_ts_input prior old layout us vs pc stack ra (SUC n) i j)
      (\s. bytes_loaded s (word pc) ht_tystamp_mc /\
           read (memory :> bytes64 stack) s = ra /\ read RBX s = FST layout /\
           read R11 s = word n /\ read R15 s = word i /\
           ht_chn_answer layout prior old us vs (ht_stamp (SUC k)) (word_sub stack (word 8)) (word(pc+16)) s)
      (ht_chn_frame layout stack)`;;

let HT_TS_STEP = prove
 (ht_ts_step_spec,
  REWRITE_TAC[ht_ts_site;ensures;ht_ts_input] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_TS_PUSH) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TS_PUSH_FRAME) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_regs]) THEN
  MP_TAC (SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`i:num`;`Bool`;`j:num`;`ht_stamp k`;`pc+22`;
    `word_sub stack (word 8):int64`;`word(pc+16):int64`] HT_TYFUN_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TYSTAMP_BYTES) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub stack (word 8):int64,8)]`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tf_frame]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_regs]) THEN
  SUBGOAL_THEN `ht_chn_frame layout stack s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TS_LINK THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_frame]) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_stamp] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE(ISPECL [`[(word pc:int64,LENGTH ht_tystamp_mc)]`;
       `ht_chn_writes layout stack`;`\s. bytes_loaded s (word pc) ht_tystamp_mc`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_BYTES_FOOTPRINT;fst HT_TYSTAMP_EXEC];
    MATCH_MP_TAC (BETA_RULE(ISPECL [`[(stack:int64,8)]`;
       `ht_chn_writes layout stack`;`\s. read (memory :> bytes64 stack) s = ra`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_WORD_FOOTPRINT]]);;

let ht_ts_loop_spec =
 `!n prior old layout us vs pc stack ra i j k.
    ht_ts_site layout pc stack /\ n < 2 EXP 64 /\ prior i Bool /\ prior j (ht_stamp k)
    ==> ensures x86
      (ht_ts_input prior old layout us vs pc stack ra n i j)
      (ht_chn_answer layout prior old us vs (ht_stamp (k+n)) stack ra)
      (ht_chn_frame layout stack)`;;

let HT_TS_LOOP = prove
 (ht_ts_loop_spec,
  INDUCT_TAC THENL
   [REWRITE_TAC[ensures;ht_ts_input;ADD_CLAUSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC (SPEC `word j:int64` (SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_TS_RETURN)) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_exit])
      (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_chn_answer;ht_chn_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
    DISJ2_TAC THEN MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(INST [`j:num`,`i:num`;`ht_stamp k`,`x:type`] (SPEC_ALL HT_CHN_BOUND)) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[ht_ts_site;ht_ty_site];ARITH_TAC];
      SUBGOAL_THEN `ht_add_graph prior j (ht_stamp k) = prior` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM;ht_add_graph] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM (LABEL_TAC "loop") THEN
  REWRITE_TAC[ensures;ARITH_RULE `k + SUC n = SUC k + n`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC (SPEC_ALL HT_TS_STEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[ht_chn_answer;WORD_RULE `word_add (word_sub a (word 8)) (word 8):int64 = a`]) THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_TS_REJECT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_exit])
      (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_chn_answer] THEN
    MATCH_MP_TAC HT_CHN_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (INST [`read RAX t`,`a:int64`] (SPEC_ALL HT_TS_MORE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_regs]) THEN
  REMOVE_THEN "loop" (MP_TAC o SPECL
   [`ht_add_graph prior (val(read RAX t)) (ht_stamp (SUC k))`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`pc:num`;`stack:int64`;`ra:int64`;`i:num`;`val(read RAX t)`;`SUC k`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_add_graph] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[ht_ts_input] THEN RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;WORD_VAL] THEN
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `t:x86state` THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_CHN_CONTINUE THEN
    MAP_EVERY EXISTS_TAC [`val(read RAX t)`;`ht_stamp (SUC k)`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CHN_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CHN_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_TYSTAMP_MACHINE = prove
 (`!n prior old layout us vs pc stack ra i.
    ht_ts_site layout pc stack /\ n < 2 EXP 64 /\ prior i Bool ==>
    ensures x86
      (ht_ts_input prior old layout us vs pc stack ra n i i)
      (ht_chn_answer layout prior old us vs (ht_stamp n) stack ra)
      (ht_chn_frame layout stack)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INST [`i:num`,`j:num`;`0`,`k:num`] (SPEC_ALL HT_TS_LOOP)) THEN
  SIMP_TAC[ht_stamp;ADD_CLAUSES]);;
