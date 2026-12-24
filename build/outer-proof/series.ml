(* Machine loop for a bounded, variable-length list of absolute slots. *)
needs "../outer-proof/slot_list.ml";;

let ht_series_mc = define_assert_from_elf "ht_series_mc" "../series.o"
 ([0x48;0x85;0xf6;0x74;0x28;0x4c;0x39;0xfd;0x73;0x27;0x4c;0x89;
   0xe2;0x4c;0x89;0xe9;0xe8;0x24;0x00;0x00;0x00;0x48;0x83;0xfa;
   0xff;0x74;0x16;0x49;0x89;0x04;0xee;0x48;0xff;0xc5;0x48;0x89;
   0xd6;0x48;0x89;0xdf;0x48;0x29;0xf7;0xeb;0xd3;0x48;0x89;0xe8;
   0xc3;0x48;0xc7;0xc0;0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc))));;

let HT_SERIES_EXEC = X86_MK_EXEC_RULE ht_series_mc;;

let ht_series_frame = new_definition
 `ht_series_frame base cap stack =
    (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11;RBP] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                memory :> bytes64 (word_sub stack (word 16));
                memory :> bytes64 (word_sub stack (word 24))] ,,
     MAYCHANGE [memory :> bytes(base,8*cap)])`;;

let ht_series_room = new_definition
 `ht_series_room a bs tbl n base cap ws pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    LENGTH (ws:int64 list) <= cap /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 24):int64,24))
      [(word pc:int64,LENGTH ht_series_mc);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (base:int64,8*cap))
      [(word pc,LENGTH ht_series_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 24),32)]`;;

let ht_series_ready = new_definition
 `ht_series_ready a bs tbl n base cap ws pc stack ra s <=>
    bytes_loaded s (word pc) ht_series_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read RBX s = word_add a (word(LENGTH bs)) /\ read RBP s = word(LENGTH ws) /\
    read R12 s = tbl /\ read R13 s = word n /\ read R14 s = base /\ read R15 s = word cap /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base ws s`;;

let ht_series_result = new_recursive_definition option_RECURSION
 `(ht_series_result base NONE s <=> read RAX s = word 18446744073709551615) /\
  (ht_series_result base (SOME ws) s <=>
     read RAX s = word(LENGTH ws) /\ ht_arena base ws s)`;;

let ht_series_spec =
 `!bs a tbl n base cap ws pc stack ra.
    ht_series_room a bs tbl n base cap ws pc stack
    ==> ensures x86 (\s. ht_series_ready a bs tbl n base cap ws pc stack ra s)
         (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
              ht_series_result base (ht_series_out n cap ws (MAP val bs)) s)
         (ht_series_frame base cap stack)`;;

let HT_SERIES_ENTER_TAC =
  REWRITE_TAC[ht_series_room;ht_series_ready;ht_series_frame;ALL;fst HT_SERIES_EXEC;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

let HT_SERIES_EMPTY = prove
 (subst [`[]:byte list`,`bs:byte list`] (snd(dest_forall ht_series_spec)),
  REWRITE_TAC[] THEN HT_SERIES_ENTER_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN X86_STEPS_TAC HT_SERIES_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[MAP;HT_SERIES_END;ht_series_result;ht_arena]);;

let ht_series_case guard =
  let vs,b = strip_forall ht_series_spec in
  let pre,post = dest_imp b in
  list_mk_forall(vs,mk_imp(mk_conj(pre,mk_conj(`~(bs:byte list = [])`,guard)),post));;

let HT_SERIES_CHECK_TAC =
  SUBGOAL_THEN `val(word(LENGTH (ws:int64 list)):int64) = LENGTH ws /\
                val(word cap:int64) = cap /\
                ~(val(word(LENGTH(bs:byte list)):int64) = 0)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n <= cap /\ cap <= 2 EXP 61 ==> n < 2 EXP 64`;
       ARITH_RULE `cap <= 2 EXP 61 ==> cap < 2 EXP 64`;
       ARITH_RULE `n < 2 EXP 64 - 1 ==> n < 2 EXP 64`;LENGTH_EQ_NIL];ALL_TAC] THEN
  X86_STEPS_TAC HT_SERIES_EXEC [1;2;3] THEN
  SUBGOAL_THEN `val(word(LENGTH (ws:int64 list)):int64) < val(word cap:int64) <=> LENGTH ws < cap`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    if concl th = `LENGTH(ws:int64 list) < cap` ||
       concl th = `~(LENGTH(ws:int64 list) < cap)`
    then RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th
    else failwith "room") THEN
  X86_STEPS_TAC HT_SERIES_EXEC [4];;

let HT_SERIES_LIMIT = prove
 (ht_series_case `~(LENGTH(ws:int64 list) < cap)`,
  HT_SERIES_ENTER_TAC THEN HT_SERIES_CHECK_TAC THEN
  X86_STEPS_TAC HT_SERIES_EXEC [5;6] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[HT_SERIES_FULL;GSYM NOT_LT;MAP_EQ_NIL;ht_series_result]);;

let HT_SERIES_CALL_TAC =
  HT_SERIES_CHECK_TAC THEN X86_STEPS_TAC HT_SERIES_EXEC [5;6;7] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_series_mc,HT_SERIES_EXEC,57,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc+57`;`word_sub stack (word 8):int64`;`word(pc+21):int64`] 8 THEN
  HT_PAIR_STACK_TAC;;

let HT_SERIES_INVALID = prove
 (ht_series_case `LENGTH(ws:int64 list) < cap /\
                    ht_decode_slot n (MAP val (bs:byte list)) = NONE`,
  HT_SERIES_ENTER_TAC THEN HT_SERIES_CALL_TAC THEN
  FIRST_ASSUM (fun th -> if concl th = `ht_decode_slot n (MAP val (bs:byte list)) = NONE`
    then RULE_ASSUM_TAC (REWRITE_RULE[ht_id_result;th]) THEN ASSUME_TAC th
    else failwith "decode") THEN
  X86_STEPS_TAC HT_SERIES_EXEC (9--12) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[HT_SERIES_BAD;MAP_EQ_NIL;ht_series_result]);;

let ht_series_next =
 `!bs a tbl n base cap ws pc stack ra x ds zs.
    ht_series_room a bs tbl n base cap ws pc stack /\ ~(bs = []) /\ LENGTH ws < cap /\
    bs = APPEND ds zs /\ ht_decode_slot n (MAP val bs) = SOME(x,MAP val zs)
    ==> ensures x86 (\s. ht_series_ready a bs tbl n base cap ws pc stack ra s)
         (\s. ht_series_ready (word_add a (word(LENGTH ds))) zs tbl n base cap
                 (CONS (word x) ws) pc stack ra s)
         (ht_series_frame base cap stack)`;;

let HT_SERIES_NEXT = prove
 (ht_series_next,
  REWRITE_TAC[ht_series_ready;HT_ARENA_CONS] THEN HT_SERIES_ENTER_TAC THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs`
    (fun h -> HT_SERIES_CALL_TAC THEN ASSUME_TAC h) THEN
  UNDISCH_TAC `ht_id_result (SOME(x,MAP val (zs:byte list))) s8` THEN
  REWRITE_TAC[ht_id_result;LENGTH_MAP;FST;SND] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_SERIES_EXEC [9] THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_SERIES_EXEC (10--16) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN
   `ht_input s16 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s16 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND;ADD1;WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

let HT_SERIES_DROP = prove
 (`!ds zs a tbl n base cap ws pc stack x.
    ht_series_room a (APPEND ds zs) tbl n base cap ws pc stack /\ LENGTH ws < cap
    ==> ht_series_room (word_add a (word(LENGTH ds))) zs tbl n base cap
                       (CONS x ws) pc stack`,
  REWRITE_TAC[ht_series_room;ALL;LENGTH_APPEND;LENGTH] THEN
  REPEAT STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC]);;

let HT_SLOT_PROGRESS = prove
 (`!bs n x zs. ht_decode_slot n (MAP val (bs:byte list)) = SOME(x,MAP val (zs:byte list))
      ==> LENGTH zs < LENGTH bs`,
  REWRITE_TAC[HT_DECODE_SLOT;ht_abs_index] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_INDEX) THEN REWRITE_TAC[LENGTH_MAP] THEN MESON_TAC[]);;

let HT_SERIES_LOOP = prove
 (ht_series_spec,
  GEN_TAC THEN WF_INDUCT_TAC `LENGTH (bs:byte list)` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `bs:byte list = []` THENL
   [SUBST_ALL_TAC (ASSUME `bs:byte list = []`) THEN MATCH_MP_TAC HT_SERIES_EMPTY THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH (ws:int64 list) < cap` THENL
   [ALL_TAC;MATCH_MP_TAC HT_SERIES_LIMIT THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `ht_decode_slot n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC))) THENL
   [MATCH_MP_TAC HT_SERIES_INVALID THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_SLOT_TRAIL) THEN
  FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC[MATCH_MP HT_SERIES_MORE th]) THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s. ht_series_ready (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)
                   tbl n base cap (CONS (word x) ws) pc stack ra s` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_series_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    MATCH_MP_TAC HT_SERIES_NEXT THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun ih ->
    MATCH_MP_TAC(MATCH_MP ih (MATCH_MP HT_SLOT_PROGRESS h)))) THEN
  MATCH_MP_TAC HT_SERIES_DROP THEN ASM_MESON_TAC[]);;
