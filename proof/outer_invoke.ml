(* The c wrapper pushes a return address before using the same
   qualified decoder as d. A nonzero result starts symbol lookup. *)
needs "../../proof/outer_constant.ml";;

let ht_oq_push = new_definition
 `ht_oq_push stack =
    MAYCHANGE [RIP;RSP;R14] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_OQ_PUSH = prove
 (`!pc stack. nonoverlapping (word pc,2497) (word_sub stack (word 8),8) ==>
   ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+198) /\ read RSP s = stack)
     (\s. read RIP s = word(pc+1328) /\ read RSP s = word_sub stack (word 8) /\
          read R14 s = word 99 /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+209))
     (ht_oq_push stack)`,
  REWRITE_TAC[ht_oq_push] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X86_SIM_TAC HT_OG_EXEC [1;2]);;

let HT_OQ_PUSH_KEEP = prove
 (`!stack s t. ht_oq_push stack s t ==>
    (read RDI t = read RDI s /\ read RSI t = read RSI s /\ ht_claim_regs s t) /\
    ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_oq_push;ht_claim_regs] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
  CONJ_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_OQ_TEST = prove
 (`!pc z.
   ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+209) /\ read RAX s = z)
     (\s. read RIP s = if z = word 0 then word(pc+737) else word(pc+218))
     ht_og_ro`,
  REWRITE_TAC[ht_og_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_EQ_0]);;

let HT_OQ_PUSH_JOIN = prove
 (`!stack s t u. ht_protected [(word_sub stack (word 24),24)] s t /\
    ht_protected [(word_sub stack (word 8),8)] t u ==>
    ht_protected [(word_sub stack (word 24),24)] s u`,
  REWRITE_TAC[ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;ASM_SIMP_TAC[]]);;

let ht_oq_selected = new_definition
 `ht_oq_selected pc stack ctx a n s <=>
    (read RSP s = stack /\ read RIP s = word(pc+737)) \/
    (read RDI s = a /\ read RSI s = n /\
      ((read RSP s = stack /\ read RIP s = word_sub (word pc) (word 582) /\
        read RCX s = ctx /\ read RDX s = word 99) \/
       (read RIP s = word(pc+1328) /\ read RSP s = word_sub stack (word 8) /\
        read R14 s = word 99 /\
        read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+209))))`;;

let ht_oq_enter_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,2497);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+126) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. ht_oq_selected pc stack ctx a (word(LENGTH bs)) s)
     (\s t. ht_claim_regs s t /\ ht_protected [(word_sub stack (word 24),24)] s t)`;;


let HT_OQ_ENTER = prove
 (ht_oq_enter_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN (fun h ->
    LABEL_TAC "decode" (MATCH_MP HT_OQ_DECIDE h) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL] h)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN USE_THEN "decode" (fun d ->
    HT_CHAIN_TAC(SPEC `ctx:int64` d)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_oq_branch;ht_claim_regs] THEN STRIP_TAC THENL
   [ht_og_now THEN ASM_REWRITE_TAC[ht_oq_selected];ALL_TAC;
    ht_og_now THEN ASM_REWRITE_TAC[ht_oq_selected]] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`] HT_OQ_PUSH) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OQ_PUSH_KEEP)) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_oq_selected] THEN
  MATCH_MP_TAC HT_OQ_PUSH_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
