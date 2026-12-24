(* Consume bytes backwards and reuse the collision-safe dictionary. *)
needs "../../proof/names.ml";;
needs "../../proof/index.ml";;

let ht_name_mc = define_assert_from_elf "ht_name_mc" "../name.o"
 ([0x53;0x55;0x41;0x54;0x48;0x89;0xfb;0x4c;0x8d;0x1c;0x37;0x48;
   0x89;0xd7;0x48;0x89;0xce;0x4d;0x89;0xc4;0x4c;0x89;0xcd;0x31;
   0xc0;0x49;0x39;0xdb;0x74;0x25;0x49;0xff;0xcb;0x41;0x0f;0xb6;
   0x0b;0x48;0xc1;0xe0;0x08;0x48;0x01;0xc1;0x4c;0x89;0xe2;0x49;
   0x89;0xe8;0xe8;0x14;0x00;0x00;0x00;0x48;0x39;0xc6;0x48;0x0f;
   0x42;0xf0;0x48;0x85;0xc0;0x75;0xd6;0x48;0x89;0xf2;0x41;0x5c;
   0x5d;0x5b;0xc3]
   @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc))));;

let HT_NAME_EXEC = X86_MK_EXEC_RULE ht_name_mc;;

let HT_NAME_BOUNDS = prove
 (`!ks cap k ks' j. LENGTH ks <= cap /\ ht_intern (ht_hash cap) cap ks k = SOME(ks',j)
   ==> LENGTH ks' <= cap /\ 0 < j /\ j <= LENGTH ks' /\
       MAX (LENGTH ks) j = LENGTH ks'`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`ht_hash cap:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (fun th ->
    if is_eq(concl th) && rhs(concl th) = `ks':int64 list` then SUBST_ALL_TAC(SYM th)
    else failwith "length") THEN
  REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

let ht_name_result = new_recursive_definition option_RECURSION
 `(ht_name_result cap base tbl NONE s <=> read RAX s = word 0) /\
  (ht_name_result cap base tbl (SOME p) s <=>
     read RAX s = word(SND p) /\ read RSI s = word(LENGTH(FST p)) /\
     ht_storage (ht_hash cap) (FST p) base s /\ ht_heads (ht_hash cap) (FST p) tbl (2 EXP 28) s)`;;

let ht_name_loop_spec =
 `!bs a ks id base cap tbl pc stack.
    LENGTH bs < 2 EXP 64 /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_name_mc);(a,LENGTH bs)]
      [(word_sub stack (word 8),8);(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_name_mc /\
           read RIP s = word(pc + 25) /\ read RSP s = stack /\
           read RBX s = a /\ read R11 s = word_add a (word(LENGTH bs)) /\
           read RDI s = base /\ read RSI s = word(LENGTH ks) /\
           read R12 s = word cap /\ read RBP s = tbl /\ read RAX s = word id /\
           ht_input s a (REVERSE bs) /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s)
      (\s. read RIP s = word(pc + 67) /\ read RSP s = stack /\
           ht_name_result cap base tbl (ht_name_fold bs cap ks id) s)
      (MAYCHANGE [RIP;RSP;RAX;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28))])`;;

let HT_NAME_BYTE_TAC code exec bind_offset =
REWRITE_TAC[HT_INPUT_APPEND;HT_INPUT_CONS;ht_input;HT_STORAGE;ht_heads;LENGTH_REVERSE] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec [1] THEN
  SUBGOAL_THEN
   `~(val(word_sub (word_add a (word(SUC(LENGTH(t:byte list)))):int64) a) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`;
                VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;NOT_SUC];ALL_TAC] THEN
  X86_STEPS_TAC exec [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub (word_add a (word(SUC n))) (word 1):int64 = word_add a (word n)`]) THEN
  X86_STEPS_TAC exec (4--9) THEN
  SUBGOAL_THEN
   `word_add (word_zx (word_zx h:int32)) (word_shl (word id) 8) =
       ht_symbol_key id (val(h:byte))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `word_zx (word_zx h:int32):int64 = word_zx (h:byte)` SUBST1_TAC THENL
     [BITBLAST_TAC;REWRITE_TAC[word_zx;WORD_SHL_WORD;GSYM WORD_ADD;ht_symbol_key] THEN
       AP_TERM_TAC THEN ARITH_TAC];ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_symbol_key id (val(h:byte))`] HT_HASH_BOUND) THEN
  SUBGOAL_THEN `cap <= 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,bind_offset,ht_bind_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_BIND_SUBROUTINE)
   [`ks:int64 list`;`ht_symbol_key id (val(h:byte))`;`base:int64`;`cap:num`;`tbl:int64`;
    subst [mk_small_numeral bind_offset,`75`] `pc + 75`;`word_sub stack (word 8):int64`;`word(pc+55):int64`] 10 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_intern_result;HT_STORAGE;ht_heads;WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC));;

let HT_FRAME_WIDEN = prove
 (`!R R':x86state->x86state->bool. !s t. R s t ==> R subsumed R' ==> R' s t`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let HT_NAME_WIDEN_TAC =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP HT_FRAME_WIDEN o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN POP_ASSUM_LIST (K ALL_TAC) THEN
  MP_TAC(SPECL [`cap:num`;`ht_symbol_key id (val(h:byte))`] HT_HASH_BOUND) THEN
  SPEC_TAC (`ht_hash cap (ht_symbol_key id (val(h:byte)))`,`d:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN SUBSUMED_MAYCHANGE_TAC;;

(* The namespace-aware variant extends the epilogue and moves the
   binder call target. Both loops end at the same relative offset. *)
let ht_replay_name_loop code exec bind_offset = prove
 (subst [lhs(concl code),`ht_name_mc`] ht_name_loop_spec,
  REWRITE_TAC[SOME_FLAGS;fst exec;ALLPAIRS;ALL] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;REVERSE;ht_name_fold] THEN
  STRIP_TAC THENL
   [REWRITE_TAC[ht_name_result;HT_STORAGE;ht_heads;WORD_ADD_0] THEN
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC exec [1;2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte))) = NONE` THENL
   [ASM_REWRITE_TAC[ht_bind;ht_name_result];ALL_TAC] THENL
   [HT_NAME_BYTE_TAC code exec bind_offset THEN
    X86_STEPS_TAC exec (11--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN HT_NAME_WIDEN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?ks' j. ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte))) =
                            SOME(ks',j)` (X_CHOOSE_THEN `ks':int64 list`
                                               (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte))) = NONE)` THEN
    SPEC_TAC (`ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte)))`,
              `p:(int64 list#num)option`) THEN MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`ks:int64 list`;`cap:num`;`ht_symbol_key id (val(h:byte))`;
                `ks':int64 list`;`j:num`] HT_NAME_BOUNDS) THEN
  ASM_REWRITE_TAC[ht_bind] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 25`
    `\s. read RSP s = stack /\ read RBX s = a /\
         read R11 s = word_add a (word(LENGTH t)) /\
         read RDI s = base /\ read RSI s = word(LENGTH ks') /\
         read R12 s = word cap /\ read RBP s = tbl /\ read RAX s = word j /\
         ht_input s a (REVERSE t) /\ ht_storage (ht_hash cap) ks' base s /\
         ht_heads (ht_hash cap) ks' tbl (2 EXP 28) s` THEN
  CONJ_TAC THENL
   [HT_NAME_BYTE_TAC code exec bind_offset THEN
    SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                  val(word j:int64) = j /\ ~(j=0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
      ASM_ARITH_TAC;ALL_TAC] THEN
    X86_STEPS_TAC exec (11--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; HT_NAME_WIDEN_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY (ASM_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC]);;

let HT_NAME_LOOP = ht_replay_name_loop ht_name_mc HT_NAME_EXEC 75;;
