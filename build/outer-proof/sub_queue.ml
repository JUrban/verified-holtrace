(* The variable arity decoder saves a parent and an even-length
   array of absolute slots. An exhausted array always rejects. *)
needs "../outer-proof/sub.ml";;
needs "../outer-proof/queue.ml";;
needs "../outer-proof/preserve.ml";;

let ht_sq_frame = new_definition
 `ht_sq_frame stack ctx base cap =
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 104),104);
                  memory :> bytes(base,8*cap)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 152));
                  memory :> bytes64 (word_add ctx (word 160));
                  memory :> bytes64 (word_add ctx (word 168));
                  memory :> bytes64 (word_add ctx (word 304))])`;;

let ht_sq_spec =
 `!bs a tbl nt nm n k wait pc stack ctx ra base cap.
    (k = 83 \/ k = 84) /\ LENGTH bs < 2 EXP 64 - 1 /\
    nt < 2 EXP 64 /\ nm < 2 EXP 64 /\ n < 2 EXP 64 /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 104),104))
       [(word pc,LENGTH ht_sub_mc);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (base,8*cap))
       [(word pc,LENGTH ht_sub_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 104),112)] /\
    ALL (nonoverlapping (ctx,312))
       [(word pc,LENGTH ht_sub_mc);(base,8*cap);(word_sub stack (word 104),112)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sub_mc /\ read RIP s = word(pc+16) /\
           read RSP s = stack /\ read RBX s = ctx /\ read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word k /\
           read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
           read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
           read (memory :> bytes64 (word_add ctx (word 288))) s = base /\
           read (memory :> bytes64 (word_add ctx (word 296))) s = word cap /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ wait = word 0 /\
            ?x ps. ht_packet nt nm n k (MAP val bs) x 0 ps /\ ht_queued ctx k x 0 s /\
              2 * LENGTH ps <= cap /\
              read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
              ht_arena base (REVERSE (MAP word (ht_pair_ids ps))) s))
      (ht_sq_frame stack ctx base cap)`;;

let HT_SQ_SAME = prove
 (`!base n s t. n <= 2 EXP 64 /\
    read (memory :> bytes(base,n)) t = read (memory :> bytes(base,n)) s
    ==> ht_same_words (base,n) s t`,
  REWRITE_TAC[ht_same_words;bytes64;READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add base (word i):int64`;`base:int64`;`8`;`n:num`]
     CONTAINED_BYTES_AS_SUBCOMPONENT_GEN) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a = b`;DIMINDEX_64] THEN
  ANTS_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i + 8 <= n /\ n <= 2 EXP 64 ==> i < 2 EXP 64`];
    DISCH_THEN(X_CHOOSE_THEN `c:(num,num)component` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]]);;

let HT_SQ_PACK = prove
 (`!base xs cap s. cap <= 2 EXP 61 /\ LENGTH xs <= cap /\ ht_arena base xs s ==>
     ?z. read (memory :> bytes(base,8*cap)) s = z /\
         !t. read (memory :> bytes(base,8*cap)) t = z ==> ht_arena base xs t`,
  REWRITE_TAC[UNWIND_THM1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_KEEP_ARENA THEN MAP_EVERY EXISTS_TAC [`cap:num`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SQ_SAME THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_SQ_PACKET = prove
 (`!nt nm n k xs i zs ps. (k = 83 \/ k = 84) /\
    ht_decode_slot n xs = SOME(i,zs) /\ ht_abs_pairs (if k = 83 then nm else nt) ps zs
    ==> ht_packet nt nm n k xs i 0 ps`,
  REWRITE_TAC[HT_DECODE_SLOT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") MP_TAC) THEN
  USE_THEN "tag" (DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ht_packet;ARITH_EQ] THEN MESON_TAC[]);;

let HT_SUB_QUEUE = prove
 (ht_sq_spec,
  REWRITE_TAC[ALL;fst HT_SUB_EXEC;ht_sq_frame;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SUB_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ;VAL_EQ_0;WORD_SUB_0]) THEN
  ASM_CASES_TAC `wait:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SUB_EXEC [2] THENL
   [ALL_TAC;X86_STEPS_TAC HT_SUB_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_SUB_EXEC (3--8) THEN HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_sub_mc,HT_SUB_EXEC,262,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc+262`;`word_sub stack (word 24):int64`;`word(pc+55):int64`] 9 THEN
  HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `ht_decode_slot n (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_id_result]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_SUB_EXEC [10] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SUB_EXEC [11;12;13] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SUB_EXEC [14;15] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 104;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i ys. ht_decode_slot n (MAP val (bs:byte list)) = SOME(i,ys)`
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_decode_slot n (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_decode_slot n (MAP val (bs:byte list))`,
              `p:(num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_SLOT_TRAIL) THEN
  SUBGOAL_THEN `LENGTH (zs:byte list) < 2 EXP 64 - 1` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;ALL_TAC] THEN
  UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s9` THEN
  ASM_REWRITE_TAC[ht_id_result;LENGTH_MAP] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_SUB_EXEC [10;11] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_SUB_EXEC (12--16) THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_SUB_EXEC (17--22) THEN HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `(if val(word_sub (word k) (word 83):int64) = 0 then word nm else word nt):int64 =
    word(if k = 83 then nm else nt)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [USE_THEN "tag" STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ;ARITH_EQ] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(if k = 83 then nm else nt) < 2 EXP 64` ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s22 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s22 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 104):int64,104)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list)) /\
    nonoverlapping (base:int64,8*cap)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 104):int64,104) (a:int64,LENGTH(bs:byte list))` THEN
    UNDISCH_TAC `nonoverlapping (base:int64,8*cap) (a:int64,LENGTH(bs:byte list))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN REPEAT DISCH_TAC THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_sub_mc,HT_SUB_EXEC,161,ht_sequence_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SEQUENCE_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`tbl:int64`;
    `if k = 83 then nm:num else nt`;`base:int64`;`cap:num`;
    `pc+161`;`word_sub stack (word 24):int64`;`word(pc+112):int64`] 23 THEN
  HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  MP_TAC(SPECL [`if k = 83 then nm:num else nt`;`cap:num`;`MAP val (zs:byte list)`;
     `base:int64`;`s23:x86state`] HT_SUB_RESULT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (read RAX s23)` THENL
   [DISCH_THEN(K ALL_TAC) THEN X86_STEPS_TAC HT_SUB_EXEC [24] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SUB_EXEC [25;26] THEN HT_PAIR_STACK_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ps:(num#num)list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    MP_TAC(SPECL [`base:int64`;`REVERSE (MAP word (ht_pair_ids ps)):int64 list`;`cap:num`;
      `s23:x86state`] HT_SQ_PACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_REVERSE;LENGTH_MAP];STRIP_TAC] THEN
    X86_STEPS_TAC HT_SUB_EXEC [24] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SUB_EXEC [25;26] THEN HT_PAIR_STACK_TAC] THENL

   [X86_STEPS_TAC HT_SUB_EXEC [27;28;29] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 104;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_SUB_EXEC (27--34) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_queued] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`ps:(num#num)list`] THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP (SPEC `s34:x86state` th)
      (ASSUME `read (memory :> bytes(base,8*cap)) s34 = z`))) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[HT_PAIR_LENGTH]) THEN ASM_REWRITE_TAC[HT_PAIR_LENGTH] THEN
    UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN DISCH_THEN (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC HT_SQ_PACKET THEN EXISTS_TAC `MAP val (zs:byte list)` THEN
    REMOVE_THEN "tag" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ht_wrap_frame_tac 104]);;
