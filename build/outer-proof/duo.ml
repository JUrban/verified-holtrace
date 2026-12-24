(* Decode consecutive physical slots against potentially different counts. *)
needs "../outer-proof/slot.ml";;

let ht_duo_mc = define_assert_from_elf "ht_duo_mc" "../duo.o"
 ([0x41;0x50;0x52;0x48;0x8d;0x04;0x37;0x50;0xe8;0x1e;0x00;0x00;
   0x00;0x5f;0x48;0x89;0xd6;0x5a;0x59;0x48;0x83;0xfe;0xff;0x74;
   0x0e;0x48;0x29;0xf7;0x50;0xe8;0x09;0x00;0x00;0x00;0x48;0x89;
   0xc1;0x58;0xc3;0x48;0x89;0xf2;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc))));;

let HT_DUO_EXEC = X86_MK_EXEC_RULE ht_duo_mc;;

let ht_decode_duo = new_definition
 `ht_decode_duo n m xs =
    ht_bind (ht_decode_slot n xs) (\p.
      ht_bind (ht_decode_slot m (SND p)) (\q. SOME(FST p,FST q,SND q)))`;;

let HT_DECODE_DUO = prove
 (`!n m xs x y zs. ht_decode_duo n m xs = SOME(x,y,zs) <=>
     ?ys. ht_abs_index n xs x ys /\ ht_abs_index m ys y zs`,
  REWRITE_TAC[ht_decode_duo;HT_BIND;EXISTS_PAIR_THM;HT_DECODE_SLOT;
              FST;SND;option_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let HT_SLOT_TRAIL = prove
 (`!n bs i ys. ht_decode_slot n (MAP val (bs:byte list)) = SOME(i,ys)
    ==> ?ds zs. bs = APPEND ds zs /\ ys = MAP val zs`,
  REWRITE_TAC[HT_DECODE_SLOT;ht_abs_index] THEN MESON_TAC[HT_INDEX_TRAIL;HT_MAP_TRAIL]);;

let ht_duo_result = new_recursive_definition option_RECURSION
 `(ht_duo_result NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_duo_result (SOME (p:num#num#num list)) s <=>
     read RAX s = word(FST p) /\ read RCX s = word(FST(SND p)) /\
     read RDX s = word(LENGTH(SND(SND p))))`;;

let HT_DUO_POP_TAC =
  HT_PAIR_STACK_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_DUO_EXEC [i] THEN HT_PAIR_STACK_TAC) (7--12));;

let HT_DUO_SUBROUTINE = prove
 (`!bs a tbl n m pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\ m < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 48),48))
      [(word pc,LENGTH ht_duo_mc); (a,LENGTH bs); (tbl,512)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_duo_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word n;word m] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_duo_result (ht_decode_duo n m (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48))])`,
  REWRITE_TAC[ALL;fst HT_DUO_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_DUO_EXEC [1;2;3;4;5] THEN
  HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_duo_mc,HT_DUO_EXEC,43,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc + 43`;`word_sub stack (word 32):int64`;`word(pc+13):int64`] 6 THEN
  ASM_CASES_TAC `ht_decode_slot n (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_id_result]) THEN
                            ASSUME_TAC th) THEN
    HT_DUO_POP_TAC THEN
    X86_STEPS_TAC HT_DUO_EXEC [13;14] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_decode_duo;ht_bind;ht_duo_result];ALL_TAC] THEN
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
  UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s6` THEN
  ASM_REWRITE_TAC[ht_id_result;LENGTH_MAP] THEN STRIP_TAC THEN
  HT_DUO_POP_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_DUO_EXEC [13;14;15] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN
   `ht_input s15 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s15 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stack (word 48):int64,48)
     (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `nonoverlapping (word_sub stack (word 48):int64,48) (a:int64,LENGTH(bs:byte list))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_duo_mc,HT_DUO_EXEC,43,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;`tbl:int64`;
    `m:num`;`pc + 43`;`word_sub stack (word 16):int64`;
    `word(pc+34):int64`] 16 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN DISCH_THEN (fun th -> REWRITE_TAC[GSYM th]) THEN
  UNDISCH_TAC `ht_id_result
     (ht_decode_slot m (MAP val (zs:byte list))) s16` THEN
  FIRST_ASSUM (fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       fst(strip_comb(lhs(concl th))) = `ht_decode_slot` then
      REWRITE_TAC[ht_decode_duo;th;ht_bind] else failwith "first reference") THEN
  SPEC_TAC (`ht_decode_slot m (MAP val (zs:byte list))`,
            `p:(num#num list)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_id_result;ht_duo_result;ht_bind] THEN
  REPEAT STRIP_TAC THEN X86_STEPS_TAC HT_DUO_EXEC [17;18] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_DUO_EXEC [19] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

