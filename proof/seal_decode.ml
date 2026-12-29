(* Dispatch by task kind before fetching any graph key. Scope markers
   require no graph access. The positive fuel case consumes one unit. *)
needs "../../proof/seal_control.ml";;

let ht_seal_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SEAL_EXEC [n];;

let ht_seal_tick = new_definition
 `ht_seal_tick = MAYCHANGE [RIP;RBP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SEAL_TICK = prove
 (`!pc k fuel. ~(fuel = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+33) /\
          read R9 s = k /\ read RBP s = fuel)
     (\s. read RIP s = word(pc + (if k = word 3 then 384 else 55)) /\
          read RBP s = ht_decl_after fuel) ht_seal_tick`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_decl_after;ht_seal_tick;SOME_FLAGS] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(fuel:int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (2--4) THEN ht_seal_branch `k:int64 = word 3` 5 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_load_spec =
 `!pc tb mb k i x.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+55) /\
          read R9 s = k /\ read R8 s = i /\ read RDI s = tb /\ read RSI s = mb /\
          read (memory :> bytes64 (ht_key_addr (if k = word 0 then mb else tb) i)) s = x)
     (\s. read RIP s = word(pc + (if k = word 0 then 188 else 81)) /\
          read R9 s = k /\ read R8 s = i /\ read R10 s = x /\ read RAX s = word_ushr x 62)
     ht_seal_ro`;;

let HT_SEAL_LOAD = prove
 (ht_seal_load_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;ht_key_addr] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC (1--4) THEN
  ht_seal_branch `k:int64 = word 0` 5 THEN
  X86_STEPS_TAC HT_SEAL_EXEC (6--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_type_spec =
 `!pc tag k i x. tag < 3 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+81) /\
          read R9 s = k /\ read R8 s = i /\ read R10 s = x /\ read RAX s = word tag)
     (\s. if tag = 0 then read RIP s = word(pc+384)
          else if tag = 1 then read RIP s = word(pc + (if k = word 2 then 118 else 147)) /\
                               read RAX s = ht_seal_word (word 1) i
          else read RIP s = word(pc+331) /\ read R9 s = k /\ read R10 s = x)
     ht_seal_ro`;;

let HT_SEAL_TYPE = prove
 (ht_seal_type_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;ht_seal_word;
    ARITH_RULE `tag < 3 <=> tag = 0 \/ tag = 1 \/ tag = 2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_SEAL_EXEC [1;2];
    X86_STEPS_TAC HT_SEAL_EXEC (1--8) THEN ht_seal_branch `k:int64 = word 2` 9;
    X86_STEPS_TAC HT_SEAL_EXEC (1--4)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV));;

let ht_seal_term_spec =
 `!pc tag i x. tag < 4 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+188) /\
          read R9 s = word 0 /\ read R8 s = i /\ read R10 s = x /\ read RAX s = word tag)
     (\s. read RIP s = word(pc + (if tag = 0 then 205 else if tag = 1 then 258
                                    else if tag = 2 then 331 else 266)) /\
          read R9 s = word 0 /\ read R8 s = i /\ read R10 s = x)
     ht_seal_ro`;;

let HT_SEAL_TERM = prove
 (ht_seal_term_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;
    ARITH_RULE `tag < 4 <=> tag = 0 \/ tag = 1 \/ tag = 2 \/ tag = 3`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_SEAL_EXEC (1--5);X86_STEPS_TAC HT_SEAL_EXEC (1--5);
    X86_STEPS_TAC HT_SEAL_EXEC [1;2];X86_STEPS_TAC HT_SEAL_EXEC [1;2;3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_name_spec =
 `!pc nb w i x n c.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+205) /\
          read R8 s = i /\ read R10 s = x /\ read R14 s = word n /\
          read R15 s = w /\ read RDX s = nb /\
          read (memory :> bytes8 (ht_key_addr nb (word_ushr x 31))) s = c)
     (\s. read R10 s = x /\
          (if c = word 118 then ht_seal_search pc F w n (ht_seal_word (word 3) i) s
           else read RIP s = word(pc+258)))
     ht_seal_ro`;;

let HT_SEAL_NAME = prove
 (ht_seal_name_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;ht_seal_search;ht_key_addr;
    ht_seal_word] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SEAL_EXEC (1--5) THEN ht_seal_branch `c:byte = word 118` 6 THENL
   [X86_STEPS_TAC HT_SEAL_EXEC (7--10);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV));;

let HT_SEAL_LEAF = prove
 (`!pc x. ensures x86
    (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+258) /\ read R10 s = x)
    (\s. ht_seal_next pc (word 1) (ht_lo31 x) s) ht_seal_ro`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;ht_seal_next;ht_lo31] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_COVER = prove
 (`!pc w n a. ensures x86
    (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+147) /\
         read R15 s = w /\ read RCX s = word n /\ read RAX s = a)
    (ht_seal_search pc T w n a) ht_seal_ro`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS;ht_seal_search] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_seal_search]);;

let HT_SEAL_FOUND = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+172))
     (\s. read RIP s = word(pc+384)) ht_seal_ro`,
  GEN_TAC THEN REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_seal_init = new_definition
 `ht_seal_init stack = MAYCHANGE [RIP;R15;R14;RBP;R8;R9;RCX] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (ht_visit_area stack)]`;;

let HT_SEAL_OPEN = prove
 (`!pc stack ty tm. nonoverlapping (word pc,417) (ht_visit_area stack,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RCX s = ty /\ read R8 s = tm)
     (\s. ht_seal_next pc (word 2) ty s /\
          read R15 s = ht_visit_area stack /\ read R14 s = word 1 /\
          read RCX s = word 0 /\ read RBP s = word 16777216 /\
          read (memory :> bytes64 (ht_visit_area stack)) s = tm)
     (ht_seal_init stack)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seal_init;ht_seal_next;SOME_FLAGS;ht_visit_area] THEN
  REWRITE_TAC[WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC (1--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
