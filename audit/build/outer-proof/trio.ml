(* A uses separate type, term and theorem counts. Its remaining suffix
   is the descriptor, which has to be checked before installation. *)
needs "../outer-proof/duo.ml";;

let ht_trio_mc = define_assert_from_elf "ht_trio_mc" "../trio.o"
 ([0x41;0x51;0x41;0x50;0x52;0x48;0x8d;0x04;0x37;0x50;0xe8;0x49;
   0x00;0x00;0x00;0x5f;0x48;0x89;0xd6;0x5a;0x59;0x41;0x58;0x48;
   0x83;0xfe;0xff;0x74;0x0c;0x48;0x29;0xf7;0x50;0xe8;0x07;0x00;
   0x00;0x00;0x41;0x58;0xc3;0x48;0x89;0xf2;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_duo_mc))));;

let HT_TRIO_EXEC = X86_MK_EXEC_RULE ht_trio_mc;;

let ht_decode_trio = new_definition
 `ht_decode_trio n m count xs =
    ht_bind (ht_decode_slot n xs) (\p.
      ht_bind (ht_decode_duo m count (SND p)) (\q. SOME(FST p,q)))`;;

let HT_DECODE_TRIO = prove
 (`!n m count xs x y z rest. ht_decode_trio n m count xs = SOME(x,y,z,rest) <=>
     ?us vs. ht_abs_index n xs x us /\ ht_abs_index m us y vs /\ ht_abs_index count vs z rest`,
  REWRITE_TAC[ht_decode_trio;HT_BIND;EXISTS_PAIR_THM;HT_DECODE_SLOT;HT_DECODE_DUO;
              FST;SND;option_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let ht_trio_result = new_recursive_definition option_RECURSION
 `(ht_trio_result NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_trio_result (SOME (p:num#num#num#num list)) s <=>
     read R8 s = word(FST p) /\ read RAX s = word(FST(SND p)) /\
     read RCX s = word(FST(SND(SND p))) /\ read RDX s = word(LENGTH(SND(SND(SND p)))))`;;

let HT_TRIO_POP_TAC =
  HT_PAIR_STACK_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_TRIO_EXEC [i] THEN HT_PAIR_STACK_TAC) (8--14));;

let HT_TRIO_SUBROUTINE = prove
 (`!bs a tbl n m count pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\ m < 2 EXP 64 /\ count < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 64),64))
      [(word pc,LENGTH ht_trio_mc); (a,LENGTH bs); (tbl,512)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_trio_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word n;word m;word count] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_trio_result (ht_decode_trio n m count (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48));
                  memory :> bytes64 (word_sub stack (word 56));
                  memory :> bytes64 (word_sub stack (word 64))])`,
  REWRITE_TAC[ALL;fst HT_TRIO_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TRIO_EXEC [1;2;3;4;5;6] THEN
  HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_trio_mc,HT_TRIO_EXEC,88,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc + 88`;`word_sub stack (word 40):int64`;`word(pc+15):int64`] 7 THEN
  ASM_CASES_TAC `ht_decode_slot n (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_id_result]) THEN
                            ASSUME_TAC th) THEN
    HT_TRIO_POP_TAC THEN
    X86_STEPS_TAC HT_TRIO_EXEC [15;16] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_decode_trio;ht_bind;ht_trio_result];ALL_TAC] THEN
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
  UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s7` THEN
  ASM_REWRITE_TAC[ht_id_result;LENGTH_MAP] THEN STRIP_TAC THEN
  HT_TRIO_POP_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TRIO_EXEC [15;16;17] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s17 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s17 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 64):int64,64)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 64):int64,64) (a:int64,LENGTH(bs:byte list))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_trio_mc,HT_TRIO_EXEC,45,ht_duo_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_DUO_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`tbl:int64`;
    `m:num`;`count:num`;`pc + 45`;`word_sub stack (word 16):int64`;
    `word(pc+38):int64`] 18 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN DISCH_THEN (fun th -> REWRITE_TAC[GSYM th]) THEN
  UNDISCH_TAC `ht_duo_result (ht_decode_duo m count (MAP val (zs:byte list))) s18` THEN
  FIRST_ASSUM (fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       fst(strip_comb(lhs(concl th))) = `ht_decode_slot` then
      REWRITE_TAC[ht_decode_trio;th;ht_bind] else failwith "first reference") THEN
  SPEC_TAC (`ht_decode_duo m count (MAP val (zs:byte list))`,
            `p:(num#num#num list)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_duo_result;ht_trio_result;ht_bind] THEN
  REPEAT STRIP_TAC THEN X86_STEPS_TAC HT_TRIO_EXEC [19] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_TRIO_EXEC [20] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
