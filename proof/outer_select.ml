(* The original outer guard uses a one-bit pending flag. *)
needs "../../proof/outer_import.ml";;
needs "../../proof/outer_opcode.ml";;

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
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`k:num`;`word(bitval fresh):int64`] HT_RAW_SELECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(word(bitval fresh):int64 = word 0) <=> fresh` ASSUME_TAC THENL
   [BOOL_CASES_TAC `fresh:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `(if k = 67 \/ k = 47 \/ 97 <= k then word(bitval fresh) else word 0):int64 =
    word(bitval (if k = 67 then fresh else ht_outer_flag k fresh))` ASSUME_TAC THENL
   [REWRITE_TAC[ht_outer_flag] THEN ASM_CASES_TAC `k = 67` THEN
    ASM_CASES_TAC `k = 47 \/ 97 <= k` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES];ASM_REWRITE_TAC[]]);;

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
