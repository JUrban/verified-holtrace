(* The fixed-arity queue only succeeds on an empty pending slot and an
   exact payload. It changes no dictionary, slot history or theorem. *)
needs "../outer-proof/fixed.ml";;

let ht_fixed_tag = new_definition
 `ht_fixed_tag k unary <=>
    if unary then k = 66 \/ k = 82 \/ k = 85
    else k = 69 \/ k = 80 \/ k = 86 \/ k = 90 \/ k = 70`;;

let ht_queued = new_definition
 `ht_queued ctx k x y s <=>
    read (memory :> bytes64 (word_add ctx (word 152))) s = word k /\
    read (memory :> bytes64 (word_add ctx (word 160))) s = word x /\
    read (memory :> bytes64 (word_add ctx (word 168))) s = word y`;;

let ht_queue_frame = new_definition
 `ht_queue_frame stack ctx =
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64));
                  memory :> bytes64 (word_add ctx (word 152));
                  memory :> bytes64 (word_add ctx (word 160));
                  memory :> bytes64 (word_add ctx (word 168))])`;;

let ht_queue_spec unary =
  vsubst [unary,`unary:bool`]
 `!bs a tbl nt nm n k wait pc stack ctx ra.
    ht_fixed_tag k unary /\ LENGTH bs < 2 EXP 64 - 1 /\ nm < 2 EXP 64 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 64),64))
       [(word pc,LENGTH ht_fixed_mc); (a,LENGTH bs); (tbl,512)] /\
    ALL (nonoverlapping (ctx,184)) [(word pc,LENGTH ht_fixed_mc);(word_sub stack (word 64),72)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fixed_mc /\
           read RIP s = word(pc + (if unary then 53 else 87)) /\
           read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word k /\
           read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ wait = word 0 /\
            ?x y. ht_packet nt nm n k (MAP val bs) x y [] /\ ht_queued ctx k x y s))
      (ht_queue_frame stack ctx)`;;

let HT_QUEUE_START_TAC =
  REWRITE_TAC[ALL;fst HT_FIXED_EXEC;ht_queue_frame;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FIXED_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ;VAL_EQ_0;WORD_SUB_0]) THEN
  ASM_CASES_TAC `wait:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_FIXED_EXEC [2] THENL
   [ALL_TAC;X86_STEPS_TAC HT_FIXED_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let ht_unary_spec = ht_queue_spec `T`;;
let ht_binary_spec = ht_queue_spec `F`;;

let HT_QUEUE_EMPTY = prove
 (`!ys:num list. !xs:num list. LENGTH xs < 2 EXP 64 - 1 /\ LENGTH ys < LENGTH xs /\
    word(LENGTH ys):int64 = word 0 ==> ys = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ys:num list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
  UNDISCH_TAC `LENGTH(ys:num list) MOD 2 EXP 64 = 0 MOD 2 EXP 64` THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `0 < 2 EXP 64`]);;

let HT_QUEUE_UNARY = prove
 (`!nm xs s. LENGTH xs < 2 EXP 64 - 1 /\
     ht_id_result (ht_decode_slot nm xs) s ==>
     ~(read RDX s = word 0) \/
     read RDX s = word 0 /\ ?x. read RAX s = word x /\ ht_abs_index nm xs x []`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `read RDX s = word 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ht_decode_slot nm xs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_id_result;FST;SND] THENL
   [CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL HT_DECODE_SLOT))) THEN
  ASM_MESON_TAC[HT_QUEUE_EMPTY;HT_ABS_INDEX;HT_INDEX]);;

let HT_QUEUE_BINARY = prove
 (`!m n xs s. LENGTH xs < 2 EXP 64 - 1 /\
     ht_duo_result (ht_decode_duo m n xs) s ==>
     ~(read RDX s = word 0) \/
     read RDX s = word 0 /\ ?x y. read RAX s = word x /\ read RCX s = word y /\
       ?ys. ht_abs_index m xs x ys /\ ht_abs_index n ys y []`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `read RDX s = word 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ht_decode_duo m n xs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_duo_result;FST;SND] THENL
   [CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL HT_DECODE_DUO))) THEN
  ASM_MESON_TAC[HT_QUEUE_EMPTY;HT_ABS_INDEX;HT_INDEX;LT_TRANS]);;

let HT_FIXED_UNARY = prove
 (ht_unary_spec,
  HT_QUEUE_START_TAC THEN
  X86_STEPS_TAC HT_FIXED_EXEC [3;4;5;6] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fixed_mc,HT_FIXED_EXEC,212,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`nm:num`;
    `pc+212`;`word_sub stack (word 16):int64`;`word(pc+83):int64`] 7 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(SPECL [`nm:num`;`MAP val (bs:byte list)`;`s7:x86state`] HT_QUEUE_UNARY) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THENL
   [ABBREV_TAC `leftover:int64 = read RDX s7`;ALL_TAC] THEN
  X86_STEPS_TAC HT_FIXED_EXEC [8;9;10] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_FIXED_EXEC [11] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(leftover:int64 = word 0)`]) THEN
    X86_STEPS_TAC HT_FIXED_EXEC [12;13;14] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_FIXED_EXEC (12--17) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_queued] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`;`0`] THEN
  USE_THEN "tag" (fun th -> ASM_REWRITE_TAC[ht_packet;REWRITE_RULE[ht_fixed_tag] th]));;

let HT_FIXED_BINARY = prove
 (ht_binary_spec,
  HT_QUEUE_START_TAC THEN
  X86_STEPS_TAC HT_FIXED_EXEC (3--9) THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `(if val(word_sub (word k) (word 70):int64) = 0 then word nm else word n):int64 =
    word(if k = 70 then nm else n)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [USE_THEN "tag" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_fixed_tag]) THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ;ARITH_EQ] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(if k = 70 then nm else n) < 2 EXP 64` ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fixed_mc,HT_FIXED_EXEC,169,ht_duo_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_DUO_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`if k = 70 then nm:num else n`;`n:num`;
    `pc+169`;`word_sub stack (word 16):int64`;`word(pc+132):int64`] 10 THEN
  HT_ARGS_STACK_TAC THEN
  MP_TAC(SPECL [`if k = 70 then nm:num else n`;`n:num`;`MAP val (bs:byte list)`;
                `s10:x86state`] HT_QUEUE_BINARY) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THENL
   [ABBREV_TAC `leftover:int64 = read RDX s10`;ALL_TAC] THEN
  X86_STEPS_TAC HT_FIXED_EXEC [11] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_FIXED_EXEC [12] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(leftover:int64 = word 0)`]) THEN
    X86_STEPS_TAC HT_FIXED_EXEC [13;14;15] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_FIXED_EXEC (13--18) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_queued] THEN
  DISJ2_TAC THEN
  W(fun (_,w) ->
    let _,body = strip_exists w in
    MAP_EVERY EXISTS_TAC (map (rand o lhand) (tl(conjuncts body)))) THEN
  USE_THEN "tag" (fun th ->
    let h = REWRITE_RULE[ht_fixed_tag] th in
    let neg = MATCH_MP (ARITH_RULE
     `k = 69 \/ k = 80 \/ k = 86 \/ k = 90 \/ k = 70 ==> ~(k = 66 \/ k = 82 \/ k = 85)`) h in
    ASM_REWRITE_TAC[ht_packet;h;neg]) THEN ASM_MESON_TAC[]);;
