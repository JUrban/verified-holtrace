(* Resolve a theorem slot and intern the nonempty suffix in a separate dictionary. *)
needs "../outer-proof/sub_queue.ml";;
needs "../../proof/name.ml";;

let ht_slash_mc = define_assert_from_elf "ht_slash_mc" "../slash.o"
 ([0x48;0x8d;0x04;0x37;0x50;0x48;0x8b;0x8b;0xb0;0x00;0x00;0x00;
   0x48;0x8b;0x93;0x90;0x00;0x00;0x00;0xe8;0x5a;0x00;0x00;0x00;
   0x5f;0x48;0x83;0xfa;0xff;0x74;0x50;0x48;0x29;0xd7;0x48;0x89;
   0xd6;0x50;0x48;0x8b;0x93;0x38;0x01;0x00;0x00;0x48;0x8b;0x8b;
   0x40;0x01;0x00;0x00;0x4c;0x8b;0x83;0x48;0x01;0x00;0x00;0x4c;
   0x8b;0x8b;0x50;0x01;0x00;0x00;0xe8;0x5d;0x01;0x00;0x00;0x59;
   0x48;0x85;0xc0;0x74;0x22;0x48;0x8b;0xbb;0x58;0x01;0x00;0x00;
   0x48;0x83;0x3c;0xc7;0x00;0x75;0x14;0x48;0xff;0xc1;0x48;0x89;
   0x0c;0xc7;0x48;0x89;0x93;0x40;0x01;0x00;0x00;0xb8;0x01;0x00;
   0x00;0x00;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_name_mc))));;

let HT_SLASH_EXEC = X86_MK_EXEC_RULE ht_slash_mc;;

let ht_slash_frame = new_definition
 `ht_slash_frame stack base cap heads =
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 48),48);
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28))])`;;

let ht_slash_read_spec =
 `!bs a tbl n pc stack ctx ra names ks base cap heads.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ht_graph ht_namekey names ks /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(a,LENGTH bs);(tbl,512);(ctx,352)]
      [(word_sub stack (word 48),48);(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALL (nonoverlapping (word_sub stack (word 48),56)) [(base,16*cap);(heads,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_slash_mc /\ read RIP s = word pc /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
           read (memory :> bytes64 (word_add ctx (word 312))) s = base /\
           read (memory :> bytes64 (word_add ctx (word 320))) s = word(LENGTH ks) /\
           read (memory :> bytes64 (word_add ctx (word 328))) s = word cap /\
           read (memory :> bytes64 (word_add ctx (word 336))) s = heads /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks heads (2 EXP 28) s)
      (\s. (read RAX s = word 0 /\ read RIP s = ra /\ read RSP s = word_add stack (word 8)) \/
           (read RIP s = word(pc+72) /\ read RSP s = stack /\
            ?i (zs:byte list). ht_abs_index n (MAP val bs) i (MAP val zs) /\
                   read RCX s = word i /\ ht_symbol_post names ks zs cap base heads s))
      (ht_slash_frame stack base cap heads)`;;

let HT_SLASH_READ = prove
 (ht_slash_read_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_SLASH_EXEC;ht_slash_frame;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;HT_STORAGE;ht_heads] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SLASH_EXEC (1--5) THEN HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_slash_mc,HT_SLASH_EXEC,114,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc+114`;`word_sub stack (word 16):int64`;`word(pc+24):int64`] 6 THEN
  HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `ht_decode_slot n (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_id_result]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_SLASH_EXEC [7] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SLASH_EXEC [8;9;10] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_SLASH_EXEC [11] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 48;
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
  UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s6` THEN
  ASM_REWRITE_TAC[ht_id_result;LENGTH_MAP] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_SLASH_EXEC [7;8] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_SLASH_EXEC (9--12) THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_SLASH_EXEC (13--17) THEN HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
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
   `ALL (nonoverlapping (word_add a (word(LENGTH (ds:byte list))):int64,LENGTH(zs:byte list)))
      [(word_sub stack (word 48),48);(base:int64,16*cap);(heads,8*(2 EXP 28))]`
   (STRIP_ASSUME_TAC o REWRITE_RULE[ALL]) THENL
   [REWRITE_TAC[ALL] THEN
    MAP_EVERY UNDISCH_TAC
     [`nonoverlapping (a:int64,LENGTH(bs:byte list)) (word_sub stack (word 48):int64,48)`;
      `nonoverlapping (a:int64,LENGTH(bs:byte list)) (base:int64,16*cap)`;
      `nonoverlapping (a:int64,LENGTH(bs:byte list)) (heads:int64,8*2 EXP 28)`] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_slash_mc,HT_SLASH_EXEC,420,ht_name_mc,
    REWRITE_RULE[ht_input;HT_STORAGE;ht_heads] HT_NAME_CONTRACT)
   [`names:num->string->bool`;`zs:byte list`;`word_add a (word(LENGTH(ds:byte list))):int64`;
    `ks:int64 list`;`base:int64`;`cap:num`;`heads:int64`;
    `pc+420`;`word_sub stack (word 16):int64`;`word(pc+71):int64`] 18 THEN
  HT_WRAP_STACK_TAC THEN HT_PAIR_STACK_TAC THEN
  UNDISCH_THEN `bs:byte list = APPEND ds zs` SUBST_ALL_TAC THEN
  let defs = [ht_symbol_post;ht_dictionary;HT_STORAGE;ht_heads] in
  RULE_ASSUM_TAC (REWRITE_RULE defs) THEN
  X86_STEPS_TAC HT_SLASH_EXEC [19] THEN HT_PAIR_STACK_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`zs:byte list`] THEN
    ASM_REWRITE_TAC (GSYM HT_DECODE_SLOT::defs);
    ht_wrap_frame_tac 48]);;
