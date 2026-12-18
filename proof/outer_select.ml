(* The leading gate records the opcode for the return guard, dispatches
   definitions and qualified terms, and drops a superseded definition
   claim when a new inference starts. *)
needs "../../proof/outer_import.ml";;

let ht_outer_select = new_definition
 `ht_outer_select pc k fresh :int64 =
    if k = 100 then word(pc+115)
    else if k = 99 then word(pc+126)
    else if k = 67 then word(pc+394)
    else if k = 116 /\ fresh then word(pc+607)
    else if k = 88 then word(pc+3421)
    else word_sub (word pc) (word 582)`;;

let ht_outer_changes = new_definition
 `ht_outer_changes ctx =
   [(word_add ctx (word 400):int64,8);(word_add ctx (word 392),8)]`;;

let ht_outer_writes = new_definition
 `ht_outer_writes ctx =
    MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 400));
               memory :> bytes64 (word_add ctx (word 392))]`;;

let ht_outer_select_spec =
 `!pc ctx k fresh.
    ~(k = 0) /\ k < 256 /\
    ALL (nonoverlapping (word pc,3578)) (ht_outer_changes ctx) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word(bitval fresh))
     (\s. read RIP s = ht_outer_select pc k fresh /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word(bitval (if k = 67 then fresh else ht_outer_flag k fresh)))
     (ht_outer_writes ctx)`;;

let HT_OUTER_SELECT = prove
 (ht_outer_select_spec,
  REWRITE_TAC[ht_outer_changes;ALL;ht_outer_writes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (word k:int64) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC (1--3) THEN
  X86_STEPS_TAC HT_OG_EXEC (4--6) THEN
  let branch test =
    ASM_CASES_TAC test THEN FIRST_X_ASSUM (fun h ->
      RULE_ASSUM_TAC (REWRITE_RULE[h] o CONV_RULE WORD_REDUCE_CONV o
        REWRITE_RULE[VAL_WORD_SUB_EQ_0;ASSUME `val(word k:int64) = k`]) THEN ASSUME_TAC h THEN
      ASSUME_TAC (ASSUME `val(word k:int64) = k`)) in
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_outer_select;ht_outer_flag;BITVAL_CLAUSES;ARITH] in
  branch `k = 100` THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [7;8] THEN branch `k = 99` THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [9;10] THEN branch `k = 67` THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_OG_EXEC [11;12] THEN branch `k = 116` THENL
   [X86_STEPS_TAC HT_OG_EXEC [13;14] THEN
    ASM_CASES_TAC `fresh:bool` THEN FIRST_X_ASSUM (fun h ->
      RULE_ASSUM_TAC (REWRITE_RULE[ARITH_EQ] o CONV_RULE WORD_REDUCE_CONV o
        REWRITE_RULE[h;BITVAL_CLAUSES;WORD_SUB_0]) THEN ASSUME_TAC h) THENL
     [done_tac;X86_STEPS_TAC HT_OG_EXEC [15] THEN done_tac THEN
       REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV];
    X86_STEPS_TAC HT_OG_EXEC [13;14] THEN branch `k = 47` THENL
     [X86_STEPS_TAC HT_OG_EXEC [15] THEN done_tac THEN
      REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV;
      X86_STEPS_TAC HT_OG_EXEC [15;16] THEN branch `97 <= k` THENL
       [SUBGOAL_THEN `~(k = 88)` ASSUME_TAC THENL [ASM_ARITH_TAC;X86_STEPS_TAC HT_OG_EXEC [17]];
        X86_STEPS_TAC HT_OG_EXEC (17--20) THEN branch `k = 88` THENL
         [done_tac;X86_STEPS_TAC HT_OG_EXEC [21]]] THEN done_tac THEN
      REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV]]);;

let HT_OUTER_WRITES = prove
 (`!ctx s t. ht_outer_writes ctx s t ==>
    (read RSP t = read RSP s /\ ht_claim_regs s t /\
     read RCX t = read RCX s /\ read RDX t = read RDX s /\
     read RDI t = read RDI s /\ read RSI t = read RSI s) /\
    ht_protected (ht_outer_changes ctx) s t`,
  REWRITE_TAC[ht_outer_writes;ht_claim_regs;ht_outer_changes] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
  CONJ_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_OUTER_FORWARD = prove
 (`!pc k fresh.
    ~(k = 100) /\ ~(k = 99) /\ ~(k = 67) /\ ~(k = 88) /\ (k = 116 ==> ~fresh) ==>
    ht_outer_select (pc+15185) k fresh = word(pc+14603)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_outer_select] THEN
  SUBGOAL_THEN `~(k = 116 /\ fresh)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_outer_landing = new_definition
 `ht_outer_landing u c xs more pc body ctx fresh s <=>
    bytes_loaded s (word pc) ht_drive_mc /\
    read RIP s = ht_outer_select (pc+15185) (val(c:byte)) fresh /\
    read RSP s = word_sub body (word 8) /\
    read (memory :> bytes64 (word_sub body (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word(val c) /\
    read RDI s = word_add u (word 1) /\ read RSI s = word(LENGTH xs) /\
    ht_input s (word_add u (word 1)) xs /\
    read R12 s = word_add u (word(2 + LENGTH xs)) /\
    read R13 s = word(LENGTH more) /\
    ht_input s (word_add u (word(2 + LENGTH xs))) more`;;

let HT_OUTER_REGULAR = prove
 (`!u c xs more pc body ctx fresh s.
    ~(val c = 100) /\ ~(val c = 99) /\ ~(val c = 67) /\ ~(val c = 88) /\ (val c = 116 ==> ~fresh) /\
    ht_outer_landing u c xs more pc body ctx fresh s ==>
    ht_export_route u pc body ctx (SOME(c,xs,more)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_landing;ht_export_route;ht_export_call;FST;SND] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HT_OUTER_FORWARD]);;

let HT_OUTER_WORD = prove
 (`!a writes s t. ht_protected writes s t /\ ALL (nonoverlapping (a,8)) writes ==>
    read (memory :> bytes64 a) t = read (memory :> bytes64 a) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `0` o REWRITE_RULE[ht_same_words] o
    MATCH_MP HT_PROTECTED_WORDS) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;

let ht_outer_landing_spec =
 `!u input c xs more pc body ctx fresh s t.
    ht_take_record input = SOME(c,xs,more) /\
    ht_outer_route u pc body ctx (SOME(c,xs,more)) s /\
    ALL (nonoverlapping (word pc,LENGTH ht_drive_mc)) (ht_outer_changes ctx) /\
    ALL (nonoverlapping (word_sub body (word 8),8)) (ht_outer_changes ctx) /\
    ALL (nonoverlapping (u,LENGTH input)) (ht_outer_changes ctx) /\
    read RIP t = ht_outer_select (pc+15185) (val c) fresh /\
    ht_outer_writes ctx s t ==>
    ht_outer_landing u c xs more pc body ctx fresh t`;;

let HT_OUTER_LANDING = prove
 (ht_outer_landing_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_route;ht_outer_call;FST;SND;ht_outer_landing] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "input" o REWRITE_RULE[HT_TAKE_RECORD;HT_TAKE_LINE])
       STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_WRITES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_outer_changes ctx`;`s:x86state`] THEN ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded];
    MP_TAC(SPECL [`word_sub body (word 8):int64`;`ht_outer_changes ctx`;`s:x86state`;`t:x86state`]
       HT_OUTER_WORD) THEN ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`ht_outer_changes ctx`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(input:byte list)` THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "input" STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC);;
