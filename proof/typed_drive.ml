(* The typed record path calls the anchor gate at +25737. EOF uses
   its first entry at +25720. Both preserve the original frame layout. *)
needs "../../proof/typed_program.ml";;
needs "../../proof/outer_loop.ml";;

let ht_td_next = new_definition
 `ht_td_next a bs pc stack ctx s <=>
     bytes_loaded s (word pc) ht_typeddrive_mc /\
     read RIP s = word(pc + 22) /\ read RSP s = stack /\ read RBX s = ctx /\
     read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs`;;

let ht_td_out = new_definition
 `ht_td_out pc stack r s <=>
     bytes_loaded s (word pc) ht_typeddrive_mc /\
     read RIP s = word(pc + 81) /\ read RSP s = stack /\ read RAX s = r`;;

let ht_td_call = new_definition
 `ht_td_call a xs k pc stack ctx ret s <=>
     bytes_loaded s (word pc) ht_typeddrive_mc /\
     read RIP s = word(pc + (if ret = 77 then 25720 else 25737)) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_td_route = new_recursive_definition option_RECURSION
 `(ht_td_route a pc stack ctx NONE s <=> ht_td_out pc stack (word 0) s) /\
  (ht_td_route a pc stack ctx (SOME(p:byte#byte list#byte list)) s <=>
     ht_td_call (word_add a (word 1)) (FST(SND p)) (val(FST p)) pc stack ctx 54 s /\
     read R12 s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read R13 s = word(LENGTH(SND(SND p))) /\
     ht_input s (word_add a (word(2 + LENGTH(FST(SND p))))) (SND(SND p)))`;;

let HT_TD_EOF = prove
 (`!a pc stack ctx. ht_drive_region a [] pc stack ==>
    ensures x86 (\s. ht_td_next a [] pc stack ctx s)
                (\s. ht_td_call a [] 0 pc stack ctx 77 s) (ht_drive_frame stack)`,
  REWRITE_TAC[ht_drive_region;ht_drive_frame;ht_td_next;ht_td_call;ALL;
              fst HT_TYPEDDRIVE_EXEC;fst HT_DRIVE_EXEC;ARITH;SOME_FLAGS;ht_input;LENGTH] THEN
  REPEAT STRIP_TAC THEN X86_SIM_TAC HT_TYPEDDRIVE_EXEC (1--5));;

let ht_td_body_spec =
 `!bs a pc stack ctx. ~(bs = []) /\ ht_drive_region a bs pc stack ==>
    ensures x86 (\s. ht_td_next a bs pc stack ctx s)
      (\s. ht_td_route a pc stack ctx (ht_take_record bs) s)
      (ht_drive_frame stack)`;;

let HT_TD_BODY = prove
 (ht_td_body_spec,
  REWRITE_TAC[ht_drive_region;ht_drive_frame;ht_td_next;ALL;
              fst HT_TYPEDDRIVE_EXEC;fst HT_DRIVE_EXEC;SOME_FLAGS;ht_input] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(word(LENGTH(bs:byte list)):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;LENGTH_EQ_NIL];ALL_TAC] THEN
  X86_STEPS_TAC HT_TYPEDDRIVE_EXEC (1--3) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_typeddrive_mc,HT_TYPEDDRIVE_EXEC,142,ht_record_mc,REWRITE_RULE[ht_input] HT_RECORD_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`pc + 142`;`word_sub stack (word 8):int64`;`word(pc+32):int64`] 4 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_record_result a (ht_take_record bs) s4` THEN
  MP_TAC(ISPEC `ht_take_record bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `xs:byte list`
      (X_CHOOSE_THEN `rest:byte list` ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ht_record_result;FST;SND;ARITH_RULE `~(54=77)`;ht_td_route;ht_td_out;ht_td_call] THEN
  STRIP_TAC THENL
   [X86_STEPS_TAC HT_TYPEDDRIVE_EXEC [5;6] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_RECORD_OPCODE) THEN
  X86_STEPS_TAC HT_TYPEDDRIVE_EXEC (5--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[word_zx] THEN
  MATCH_MP_TAC HT_RECORD_SPANS THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`c:byte`] THEN
  ASM_REWRITE_TAC[ht_input]);;

let HT_TD_FINISH = prove
 (`!pc stack r.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_typeddrive_mc /\ read RIP s = word(pc + 77) /\
           read RSP s = stack /\ read RAX s = r)
      (\s. ht_td_out pc stack r s) (ht_drive_frame stack)`,
  REWRITE_TAC[ht_drive_frame;ht_td_out;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN X86_SIM_TAC HT_TYPEDDRIVE_EXEC [1]);;

let HT_TD_EXIT = prove
 (`!pc stack ra b x y r.
    ensures x86
      (\s. ht_td_out pc (word_sub stack (word 24)) r s /\ ht_drive_saved stack ra b x y s)
      (\s. ht_drive_return stack ra b x y r s)
      (MAYCHANGE [RIP;RSP;RBX;R12;R13] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_td_out;ht_drive_saved;ht_drive_return] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_TYPEDDRIVE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_td_begin = new_definition
 `ht_td_begin a bs pc stack ra b x y ctx s <=>
    bytes_loaded s (word pc) ht_typeddrive_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = ctx /\ ht_input s a bs`;;

let ht_td_start_spec =
 `!bs a pc stack ra b x y ctx. ht_drive_storage a bs pc stack ==>
    ensures x86
      (\s. ht_td_begin a bs pc stack ra b x y ctx s)
      (\s. ht_drive_saved stack ra b x y s /\
        (if ?body. bs = APPEND ht_magic body
         then ?body. bs = APPEND ht_magic body /\
            ht_td_next (word_add a (word 11)) body pc (word_sub stack (word 24)) ctx s
         else ht_td_out pc (word_sub stack (word 24)) (word 0) s))
      (ht_drive_init_frame stack)`;;

let HT_TD_START = prove
 (ht_td_start_spec,
  REWRITE_TAC[ht_drive_storage;ht_drive_init_frame;ht_td_begin;ht_drive_saved;
              ht_td_next;ht_td_out;ALL;fst HT_TYPEDDRIVE_EXEC;fst HT_DRIVE_EXEC;SOME_FLAGS;ht_input] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_TYPEDDRIVE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--5)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `24+8=32`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_typeddrive_mc,HT_TYPEDDRIVE_EXEC,87,ht_header_mc,REWRITE_RULE[ht_input] HT_HEADER_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`pc + 87`;`word_sub stack (word 32):int64`;`word(pc+13):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_header_result a bs s6` THEN REWRITE_TAC[ht_header_result] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC;X86_STEPS_TAC HT_TYPEDDRIVE_EXEC [7;8;9] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(val(word_sub (word(LENGTH(bs:byte list) - 11))
                              (word 18446744073709551615):int64) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(bs:byte list) - 11 < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYPEDDRIVE_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `body:byte list` ASSUME_TAC) THEN
  EXISTS_TAC `body:byte list` THEN
  UNDISCH_TAC `read (memory :> bytelist (a,LENGTH bs)) s9 = bs` THEN
  ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND;HT_HEADER_LENGTH;LENGTH_APPEND;
                  ARITH_RULE `(11 + n) - 11 = n`] THEN MESON_TAC[]);;

let ht_td_resume = new_definition
 `ht_td_resume a bs pc stack ctx s <=>
     bytes_loaded s (word pc) ht_typeddrive_mc /\
     read RIP s = word(pc + 59) /\ read RSP s = stack /\ read RBX s = ctx /\
     read R12 s = a /\ read R13 s = word(LENGTH bs) /\ ht_input s a bs`;;

let HT_TD_RESUME = prove
 (`!a bs pc stack ctx.
    ensures x86 (\s. ht_td_resume a bs pc stack ctx s)
      (\s. ht_td_next a bs pc stack ctx s)
      (ht_drive_frame stack)`,
  REWRITE_TAC[ht_td_resume;ht_drive_frame;ht_td_next;SOME_FLAGS;ht_input] THEN
  REPEAT GEN_TAC THEN X86_SIM_TAC HT_TYPEDDRIVE_EXEC [1;2;3]);;

let HT_TD_JUMP = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_typeddrive_mc /\ read RIP s = word(pc+54))
     (\s. read RIP s = word(pc+15190))
     (MAYCHANGE [RIP] ,, MAYCHANGE [events])`,
  GEN_TAC THEN X86_SIM_TAC HT_TYPEDDRIVE_EXEC [1]);;
