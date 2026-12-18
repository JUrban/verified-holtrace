(* The external result consists of a name ID and the updated size. *)
needs "../../proof/name_loop.ml";;
needs "../../proof/pair.ml";;

let ht_name_return = new_recursive_definition option_RECURSION
 `(ht_name_return cap base tbl NONE s <=> read RAX s = word 0) /\
  (ht_name_return cap base tbl (SOME p) s <=>
     read RAX s = word(SND p) /\ read RDX s = word(LENGTH(FST p)) /\
     ht_storage (ht_hash cap) (FST p) base s /\ ht_heads (ht_hash cap) (FST p) tbl (2 EXP 24) s)`;;

let HT_NAME_CORE = GEN `bs:byte list`
  (REWRITE_RULE[REVERSE_REVERSE;LENGTH_REVERSE;ht_input;HT_STORAGE;ht_heads]
     (SPEC `REVERSE(bs:byte list)` HT_NAME_LOOP));;

let HT_NAME_SUBROUTINE = prove
 (`!bs a ks base cap tbl pc stack ra.
    LENGTH bs < 2 EXP 64 /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_name_mc);(a,LENGTH bs)]
      [(word_sub stack (word 32),32);(base,16*cap);(tbl,8*(2 EXP 24))] /\
    ALL (nonoverlapping (word_sub stack (word 32),40)) [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_name_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);base;word(LENGTH ks);word cap;tbl] s /\
           ht_input s a bs /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_name_return cap base tbl (ht_name_fold (REVERSE bs) cap ks 0) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 24))])`,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_NAME_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
            [`RBX`;`RBP`;`R12`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_NAME_EXEC (1--10) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_name_mc,HT_NAME_EXEC,0,ht_name_mc,HT_NAME_CORE)
   [`bs:byte list`;`a:int64`;`ks:int64 list`;`0`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc:num`;`word_sub stack (word 24):int64`] 11 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_name_result cap base tbl (ht_name_fold (REVERSE bs) cap ks 0) s11` THEN
  SPEC_TAC (`ht_name_fold (REVERSE bs) cap ks 0`,`p:(int64 list#num)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_name_result;ht_name_return;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_NAME_EXEC [i] THEN HT_PAIR_STACK_TAC) (12--16)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NAME_ROOM = prove
 (`!bs cap ks id. LENGTH ks + LENGTH bs <= cap ==>
     ~(ht_name_fold bs cap ks id = NONE)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_name_fold;option_DISTINCT;LENGTH] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte))) = NONE)`
   MP_TAC THENL [REWRITE_TAC[HT_INTERN_FULL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPEC `ht_intern (ht_hash cap) cap ks (ht_symbol_key id (val(h:byte)))`
    (prove (`!p:(int64 list#num)option. p = NONE \/ ?ks j. p = SOME(ks,j)`,
      MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind;option_DISTINCT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_INTERN_LENGTH) THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ht_symbol_post = new_definition
 `ht_symbol_post names ks bs cap base tbl s <=>
   (if val(read RAX s) = 0 then bs = [] \/ cap < LENGTH ks + LENGTH bs
    else
      ?names' ks' text.
        ht_symbol (MAP val bs) = SOME text /\
        ht_graph ht_namekey names' ks' /\ names' (val(read RAX s)) text /\
        ht_dictionary (ht_hash cap) cap base tbl (2 EXP 24) ks' s /\
        LENGTH ks' = val(read RDX s) /\ (!i x. names i x ==> names' i x))`;;

let HT_NAME_OUTPUT = prove
 (`!names ks bs cap base tbl s.
     ht_graph ht_namekey names ks /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
     ht_name_return cap base tbl (ht_name_fold (REVERSE bs) cap ks 0) s ==>
     ht_symbol_post names ks bs cap base tbl s`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bs:byte list = []` THENL
   [ASM_REWRITE_TAC[REVERSE;ht_name_fold;ht_name_return;ht_symbol_post] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0];ALL_TAC] THEN
  ASM_CASES_TAC `ht_name_fold (REVERSE(bs:byte list)) cap ks 0 = NONE` THENL
   [ASM_REWRITE_TAC[ht_name_return;ht_symbol_post] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN
    MP_TAC(SPECL [`REVERSE(bs:byte list)`;`cap:num`;`ks:int64 list`;`0`] HT_NAME_ROOM) THEN
    ASM_REWRITE_TAC[LENGTH_REVERSE] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?ks' j. ht_name_fold (REVERSE(bs:byte list)) cap ks 0 = SOME(ks',j)`
   (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_name_fold (REVERSE(bs:byte list)) cap ks 0 = NONE)` THEN
    SPEC_TAC (`ht_name_fold (REVERSE(bs:byte list)) cap ks 0`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_name_return;ht_symbol_post] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`bs:byte list`;`names:num->string->bool`;`ks:int64 list`;
                `cap:num`;`ks':int64 list`;`j:num`] HT_NAME_RESOLVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < j /\ j <= LENGTH(ks':int64 list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `val(word j:int64) = j /\
      val(word(LENGTH(ks':int64 list)):int64) = LENGTH ks' /\ ~(j=0)`
     STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
    [`names':num->string->bool`;`ks':int64 list`;`text:string`] THEN
  ASM_REWRITE_TAC[ht_dictionary] THEN ASM_MESON_TAC[ht_graph]);;

let HT_NAME_CONTRACT = prove
 (`!names bs a ks base cap tbl pc stack ra.
    ht_graph ht_namekey names ks /\ LENGTH bs < 2 EXP 64 /\ LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_name_mc);(a,LENGTH bs)]
      [(word_sub stack (word 32),32);(base,16*cap);(tbl,8*(2 EXP 24))] /\
    ALL (nonoverlapping (word_sub stack (word 32),40)) [(base,16*cap);(tbl,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_name_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);base;word(LENGTH ks);word cap;tbl] s /\
           ht_input s a bs /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_symbol_post names ks bs cap base tbl s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 24))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_name_return cap base tbl (ht_name_fold (REVERSE bs) cap ks 0) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_NAME_OUTPUT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_NAME_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
