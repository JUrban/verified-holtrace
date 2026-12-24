(* The driver passes either the variable or the constant namespace
   in R14. The extra suffix entry participates in exact key comparison. *)
needs "../../proof/name.ml";;

let ht_qualify_mc = define_assert_from_elf "ht_qualify_mc" "../qualify.o"
 ([0x53;0x55;0x41;0x54;0x48;0x89;0xfb;0x4c;0x8d;0x1c;0x37;0x48;
   0x89;0xd7;0x48;0x89;0xce;0x4d;0x89;0xc4;0x4c;0x89;0xcd;0x31;
   0xc0;0x49;0x39;0xdb;0x74;0x25;0x49;0xff;0xcb;0x41;0x0f;0xb6;
   0x0b;0x48;0xc1;0xe0;0x08;0x48;0x01;0xc1;0x4c;0x89;0xe2;0x49;
   0x89;0xe8;0xe8;0x33;0x00;0x00;0x00;0x48;0x39;0xc6;0x48;0x0f;
   0x42;0xf0;0x48;0x85;0xc0;0x75;0xd6;0x48;0x85;0xc0;0x74;0x1a;
   0x48;0xc1;0xe0;0x08;0x4a;0x8d;0x0c;0x30;0x4c;0x89;0xe2;0x49;
   0x89;0xe8;0xe8;0x0f;0x00;0x00;0x00;0x48;0x39;0xc6;0x48;0x0f;
   0x42;0xf0;0x48;0x89;0xf2;0x41;0x5c;0x5d;0x5b;0xc3]
   @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc))));;

let HT_QUALIFY_EXEC = X86_MK_EXEC_RULE ht_qualify_mc;;

let HT_QUALIFY_LOOP = ht_replay_name_loop ht_qualify_mc HT_QUALIFY_EXEC 106;;

let HT_QUALIFY_CORE = GEN `bs:byte list`
  (REWRITE_RULE[REVERSE_REVERSE;LENGTH_REVERSE;ht_input;HT_STORAGE;ht_heads]
     (SPEC `REVERSE(bs:byte list)` HT_QUALIFY_LOOP));;

let HT_QUALIFY_FOLD = prove
 (`!bs tag cap ks id.
     ht_name_fold (APPEND bs [tag]) cap ks id =
       ht_bind (ht_name_fold bs cap ks id)
         (\p. ht_intern (ht_hash cap) cap (FST p) (ht_symbol_key (SND p) (val tag)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_name_fold] THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ht_bind] THEN
    STRUCT_CASES_TAC (ISPEC `ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(tag:byte)))`
       (cases "option")) THEN REWRITE_TAC[ht_bind;PAIR];
    ASM_REWRITE_TAC[HT_BIND_ASSOC]]);;

let HT_NAME_USED = prove
 (`!bs cap ks id ks' j.
    LENGTH ks <= cap /\ id <= LENGTH ks /\ ht_name_fold bs cap ks id = SOME(ks',j)
    ==> LENGTH ks' <= cap /\ j <= LENGTH ks' /\ (j = 0 <=> bs = [] /\ id = 0)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_name_fold;option_INJ;PAIR_EQ;NOT_CONS_NIL;HT_BIND;EXISTS_PAIR_THM] THENL
   [MESON_TAC[];REPEAT GEN_TAC THEN STRIP_TAC] THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_NAME_BOUNDS (CONJ h th)))) THEN
  ASM_MESON_TAC[LT_NZ]);;

let ht_qualify_add_spec =
 `!tag ks id base cap tbl pc stack.
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ 0 < id /\ id <= LENGTH ks /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALL (nonoverlapping (word pc,LENGTH ht_qualify_mc))
      [(word_sub stack (word 8),8);(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_qualify_mc /\
           read RIP s = word(pc + 67) /\ read RSP s = stack /\
           read RDI s = base /\ read RSI s = word(LENGTH ks) /\
           read R12 s = word cap /\ read RBP s = tbl /\ read RAX s = word id /\
           read R14 s = word(val(tag:byte)) /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s)
      (\s. read RIP s = word(pc + 98) /\ read RSP s = stack /\
           ht_name_result cap base tbl (ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val tag))) s)
      (MAYCHANGE [RIP;RSP;RAX;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28))])`;;

let HT_QUALIFY_ADD = prove
 (ht_qualify_add_spec,
  REWRITE_TAC[SOME_FLAGS;fst HT_QUALIFY_EXEC;ALL;ht_input;HT_STORAGE;ht_heads] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                val(word id:int64) = id /\ ~(id=0) /\ cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_QUALIFY_EXEC (1--7) THEN
  SUBGOAL_THEN `val(word(val(tag:byte)):int64) = val tag` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `tag:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word(2 EXP 8 * id + 1 * val(word(val(tag:byte)):int64)) =
      ht_symbol_key id (val tag)` (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SHL_WORD;GSYM WORD_ADD;th])) THENL
   [ASM_REWRITE_TAC[ht_symbol_key;MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_symbol_key id (val(tag:byte))`] HT_HASH_BOUND) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_qualify_mc,HT_QUALIFY_EXEC,106,ht_bind_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_BIND_SUBROUTINE)
   [`ks:int64 list`;`ht_symbol_key id (val(tag:byte))`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc + 106`;`word_sub stack (word 8):int64`;`word(pc+91):int64`] 8 THEN
  MP_TAC(ISPEC `ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(tag:byte)))`
    (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (MP_TAC o REWRITE_RULE[EXISTS_PAIR_THM])) THENL
   [ALL_TAC;DISCH_THEN(X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THEN
    MP_TAC(SPECL [`ks:int64 list`;`cap:num`;`ht_symbol_key id (val(tag:byte))`;
                 `ks':int64 list`;`j:num`] HT_NAME_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC]] THEN
  FIRST_ASSUM (fun eqn -> RULE_ASSUM_TAC (REWRITE_RULE[check (fun th ->
    is_eq(concl th) && fst(strip_comb(lhs(concl th))) = `ht_intern`) eqn;ht_intern_result;HT_STORAGE;ht_heads;WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN ASSUME_TAC eqn) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC HT_QUALIFY_EXEC [9;10] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_name_result;HT_STORAGE;ht_heads] THEN
  REPEAT CONJ_TAC THEN TRY (COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC THEN NO_TAC) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP HT_FRAME_WIDEN o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN POP_ASSUM_LIST (K ALL_TAC) THEN
  MP_TAC(SPECL [`cap:num`;`ht_symbol_key id (val(tag:byte))`] HT_HASH_BOUND) THEN
  SPEC_TAC (`ht_hash cap (ht_symbol_key id (val(tag:byte)))`,`d:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let ht_qualify_sub_spec =
 `!tag bs a ks base cap tbl pc stack ra.
    LENGTH bs < 2 EXP 64 /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_qualify_mc);(a,LENGTH bs)]
      [(word_sub stack (word 32),32);(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALL (nonoverlapping (word_sub stack (word 32),40)) [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_qualify_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read R14 s = word(val(tag:byte)) /\
           C_ARGUMENTS [a;word(LENGTH bs);base;word(LENGTH ks);word cap;tbl] s /\
           ht_input s a bs /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_name_return cap base tbl
              (if bs = [] then NONE else ht_name_fold (REVERSE (CONS tag bs)) cap ks 0) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28))])`;;

let HT_QUALIFY_SUBROUTINE = prove
 (ht_qualify_sub_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_QUALIFY_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
            [`RBX`;`RBP`;`R12`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_QUALIFY_EXEC (1--10) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_qualify_mc,HT_QUALIFY_EXEC,0,ht_qualify_mc,HT_QUALIFY_CORE)
   [`bs:byte list`;`a:int64`;`ks:int64 list`;`0`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc:num`;`word_sub stack (word 24):int64`] 11 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_name_result cap base tbl (ht_name_fold (REVERSE bs) cap ks 0) s11` THEN
  REWRITE_TAC[REVERSE;HT_QUALIFY_FOLD] THEN
  let pop a = EVERY(map (fun i -> X86_STEPS_TAC HT_QUALIFY_EXEC [i] THEN HT_PAIR_STACK_TAC)
    (a--(a+4))) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ASM_CASES_TAC `bs:byte list = []` THENL
   [ASM_REWRITE_TAC[REVERSE;ht_name_fold;ht_name_result;ht_name_return] THEN
    STRIP_TAC THEN X86_STEPS_TAC HT_QUALIFY_EXEC [12;13] THEN pop 14;ALL_TAC] THEN
  MP_TAC(ISPEC `ht_name_fold (REVERSE(bs:byte list)) cap ks 0` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (MP_TAC o REWRITE_RULE[EXISTS_PAIR_THM])) THENL
   [ASM_REWRITE_TAC[ht_name_result;ht_name_return;ht_bind] THEN
    DISCH_TAC THEN X86_STEPS_TAC HT_QUALIFY_EXEC [12;13] THEN pop 14;
    DISCH_THEN(X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC))] THEN
  MP_TAC(SPECL [`REVERSE(bs:byte list)`;`cap:num`;`ks:int64 list`;`0`;
     `ks':int64 list`;`j:num`] HT_NAME_USED) THEN
  SUBGOAL_THEN `~(REVERSE(bs:byte list) = [])` ASSUME_TAC THENL
   [DISCH_THEN (MP_TAC o AP_TERM `REVERSE:byte list->byte list`) THEN
    ASM_REWRITE_TAC[REVERSE_REVERSE;REVERSE];ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_0;GSYM LT_NZ;ht_name_result;ht_bind;HT_STORAGE;ht_heads] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_qualify_mc,HT_QUALIFY_EXEC,0,ht_qualify_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_QUALIFY_ADD)
   [`tag:byte`;`ks':int64 list`;`j:num`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc:num`;`word_sub stack (word 24):int64`] 12 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_name_result cap base tbl (ht_intern (ht_hash cap) cap ks' (ht_symbol_key j (val(tag:byte)))) s12` THEN
  SPEC_TAC (`ht_intern (ht_hash cap) cap ks' (ht_symbol_key j (val(tag:byte)))`,`p:(int64 list#num)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_name_result;ht_name_return;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN pop 13);;

let ht_qualified = new_definition
 `ht_qualified names ks tag bs cap base tbl s <=>
   (if val(read RAX s) = 0 then bs = [] \/ cap < LENGTH ks + LENGTH bs + 1
    else
      ?names' ks' text.
        ht_symbol (MAP val bs) = SOME text /\
        ht_graph ht_namekey names' ks' /\ names' (val(read RAX s)) (CONS (ht_char(val(tag:byte))) text) /\
        ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s /\
        LENGTH ks' = val(read RDX s) /\ (!i x. names i x ==> names' i x))`;;

let HT_QUALIFY_OUTPUT = prove
 (`!names ks tag bs cap base tbl s.
     ht_graph ht_namekey names ks /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
     ht_name_return cap base tbl
       (if bs = [] then NONE else ht_name_fold (REVERSE (CONS tag bs)) cap ks 0) s ==>
     ht_qualified names ks tag bs cap base tbl s`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[ht_name_return;ht_qualified] THEN SIMP_TAC[VAL_WORD_0];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HT_NAME_OUTPUT) THEN
  ASM_REWRITE_TAC[ht_symbol_post;ht_qualified;HT_SYMBOL_BYTES;NOT_CONS_NIL;LENGTH;MAP;
    ARITH_RULE `m + SUC n = m + n + 1`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let HT_QUALIFY_CONTRACT = prove
 (`!names tag bs a ks base cap tbl pc stack ra.
    ht_graph ht_namekey names ks /\ LENGTH bs < 2 EXP 64 /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_qualify_mc);(a,LENGTH bs)]
      [(word_sub stack (word 32),32);(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALL (nonoverlapping (word_sub stack (word 32),40)) [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_qualify_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read R14 s = word(val(tag:byte)) /\
           C_ARGUMENTS [a;word(LENGTH bs);base;word(LENGTH ks);word cap;tbl] s /\
           ht_input s a bs /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_qualified names ks tag bs cap base tbl s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_name_return cap base tbl
          (if bs = [] then NONE else ht_name_fold (REVERSE (CONS tag bs)) cap ks 0) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_QUALIFY_OUTPUT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_QUALIFY_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
