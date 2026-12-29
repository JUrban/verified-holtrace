(* Start at the byte after b and consume precisely the encoded arity
   and that many operands. The remaining bytes identify the operator. *)
needs "../outer-proof/tyarity.ml";;

let ht_tyread_mc = define_assert_from_elf "ht_tyread_mc" "../tyread.o"
 ([0x4c;0x8d;0x34;0x37;0x48;0x8b;0x93;0x90;0x00;0x00;0x00;0x4c;
   0x89;0xf9;0xe8;0x90;0x01;0x00;0x00;0x48;0x83;0xfa;0xff;0x0f;
   0x84;0x83;0x01;0x00;0x00;0x49;0x89;0xc5;0x49;0x89;0xc7;0x48;
   0x89;0xd6;0x4c;0x89;0xf7;0x48;0x29;0xf7]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_typaram_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyarity_mc))));;

let HT_TYREAD_EXEC = X86_MK_EXEC_RULE ht_tyread_mc;;
let HT_TYR_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyread_mc ht_typaram_mc 44;;

let ht_tyr_room = new_definition
 `ht_tyr_room a bs tbl ctx tb ws arr cap pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ LENGTH (ws:int64 list) <= 2 EXP 61 /\
    cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 32):int64,32))
      [(word pc:int64,767);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws)] /\
    ALL (nonoverlapping (arr:int64,8*cap))
      [(word pc,767);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws);
       (word_sub stack (word 32),40)]`;;

let ht_tyr_in = new_definition
 `ht_tyr_in a bs tbl ctx tb ws arr cap pc stack ra s <=>
    bytes_loaded s (word pc) ht_tyread_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RBX s = ctx /\
    read RBP s = arr /\ read R15 s = word cap /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH ws) /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
    ht_arena tb ws s /\ ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_tyr_start_frame = new_definition
 `ht_tyr_start_frame stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11;R13;R14;R15] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32))]`;;

let ht_tyr_bad = new_definition
 `ht_tyr_bad stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0`;;

let ht_tyr_start_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra.
    ht_tyr_room a bs tbl ctx tb ws arr cap pc stack ==>
    ensures x86
      (\s. ht_tyr_in a bs tbl ctx tb ws arr cap pc stack ra s)
      (\s. ht_tyr_bad stack ra s \/
       ?n ds zs. bs = APPEND ds zs /\ ht_read_mag (MAP val bs) = SOME(n,MAP val zs) /\
         n <= cap /\ n <= LENGTH zs /\ read R13 s = word n /\
         ht_tp_ready (word_add a (word(LENGTH ds))) zs tbl ctx tb ws n arr [] (pc+44) stack ra s)
      (ht_tyr_start_frame stack)`;;

let HT_TYR_START = prove
 (ht_tyr_start_spec,
  REWRITE_TAC[ht_tyr_room;ht_tyr_in;ht_tyr_bad;ht_tyr_start_frame;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SUC cap < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYREAD_EXEC (1--4) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tyread_mc,HT_TYREAD_EXEC,419,ht_tyarity_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_TYARITY)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`cap:num`;
    `pc+419`;`word_sub stack (word 8):int64`;`word(pc+19):int64`] 5 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(ISPEC `ht_tycount cap (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `args:num list` ASSUME_TAC))) THEN
  UNDISCH_TAC `ht_id_result (ht_tycount cap (MAP val (bs:byte list))) s5` THEN
  ASM_REWRITE_TAC[ht_id_result;FST;SND] THEN STRIP_TAC THENL
   [X86_STEPS_TAC HT_TYREAD_EXEC (6--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_READ_MAG] o
    MATCH_MP (fst(EQ_IMP_RULE(MATCH_MP (SPEC_ALL (SPECL
     [`cap:num`;`MAP val (bs:byte list)`;`n:num`;`args:num list`] HT_TYCOUNT))
     (ASSUME `SUC cap < 2 EXP 64`))))) THEN
  FIRST_ASSUM (X_CHOOSE_THEN `rs:num list` ASSUME_TAC o MATCH_MP HT_MAG_TRAIL) THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list` (X_CHOOSE_THEN `zs:byte list`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) o MATCH_MP HT_MAP_TRAIL) THEN
  UNDISCH_THEN `MAP val (bs:byte list) = APPEND rs (MAP val (zs:byte list))` (K ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_MAP]) THEN
  X86_STEPS_TAC HT_TYREAD_EXEC [6] THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYREAD_EXEC (7--12) THEN ENSURES_FINAL_STATE_TAC THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`ds:byte list`;`zs:byte list`] THEN
  SUBGOAL_THEN `ht_input s12 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s12 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TYR_BYTES) THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs` (fun h ->
   ASM_REWRITE_TAC[GSYM h;ht_tp_ready;HT_READ_MAG;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;
                   ht_arena;LENGTH;MULT_CLAUSES;WORD_ADD_0;LT] THEN
   REWRITE_TAC[h;LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE));;

let ht_tyr_writes = new_definition
 `ht_tyr_writes stack arr cap =
    [(word_sub stack (word 32):int64,32);(arr:int64,8*cap)]`;;

let ht_tyr_frame = new_definition
 `ht_tyr_frame stack arr cap s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (ht_tyr_writes stack arr cap) s t`;;

let HT_TYR_START_KEEP = prove
 (`!stack arr cap s t. ht_tyr_start_frame stack s t ==> ht_tyr_frame stack arr cap s t`,
  REWRITE_TAC[ht_tyr_start_frame;ht_tyr_frame;ht_tyr_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TYR_PARAM_KEEP = prove
 (`!stack arr cap s t. ht_tp_frame arr cap stack s t ==>
    ht_tyr_frame stack arr cap s t /\ read R13 t = read R13 s`,
  REWRITE_TAC[ht_tp_frame;ht_tyr_frame;ht_tyr_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TYR_TRANS = prove
 (`!stack arr cap s t u. ht_tyr_frame stack arr cap s t /\ ht_tyr_frame stack arr cap t u
     ==> ht_tyr_frame stack arr cap s u`,
  REWRITE_TAC[ht_tyr_frame;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_TYR_DROP = prove
 (`!a ds zs tbl ctx tb ws n arr cap pc stack.
    ht_tyr_room a (APPEND ds zs) tbl ctx tb ws arr cap pc stack /\ n <= cap ==>
    ht_tp_room (word_add a (word(LENGTH ds))) zs tbl ctx tb ws n arr cap [] (pc+44) stack`,
  REWRITE_TAC[ht_tyr_room;ht_tp_room;ALL;LENGTH_APPEND;LENGTH;fst HT_TYPARAM_EXEC] THEN
  REPEAT STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC]);;

let ht_tyr_result = new_definition
 `ht_tyr_result stack ra prior tys arr cap a bs s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/
     ?n args. ht_read_mag (MAP val (bs:byte list)) = SOME(n,args) /\
        n <= cap /\ n <= LENGTH args /\ read R13 s = word n /\
        ht_tp_ok arr prior tys n args (word_add a (word(LENGTH bs))) s)`;;

let ht_tyread_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra prior tys.
    ht_tyr_room a bs tbl ctx tb ws arr cap pc stack /\
    ht_entries (ht_type_slot prior) tys ws ==>
    ensures x86
      (ht_tyr_in a bs tbl ctx tb ws arr cap pc stack ra)
      (ht_tyr_result stack ra prior tys arr cap a bs)
      (ht_tyr_frame stack arr cap)`;;

let HT_TYREAD_MACHINE = prove
 (ht_tyread_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;
    `ws:int64 list`;`arr:int64`;`cap:num`;`pc:num`;`stack:int64`;`ra:int64`] HT_TYR_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`cap:num`] HT_TYR_START_KEEP))) THEN
  REWRITE_TAC[ht_tyr_bad] THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tyr_result];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`;`zs:byte list`;`word_add a (word(LENGTH (ds:byte list))):int64`;
    `tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;`arr:int64`;`cap:num`;
    `pc+44`;`stack:int64`;`ra:int64`;`prior:num->type->bool`;`tys:type list`] HT_TYPARAM_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TYR_DROP THEN ASM_MESON_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_TYR_PARAM_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_tyr_result] THEN
    UNDISCH_THEN `(bs:byte list) = APPEND ds zs` (fun h ->
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`MAP val (zs:byte list)`] THEN
      ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_REWRITE_TAC[h;LENGTH_APPEND;WORD_ADD;WORD_ADD_ASSOC]);
    MATCH_MP_TAC HT_TYR_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;
