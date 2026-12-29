(* The caller supplies the dispatch code immediately after this prefix. *)
needs "../../proof/quartet.ml";;

let ht_drive_mc = define_assert_from_elf "ht_drive_mc" "../typeddrive.o"
 ([0x53;0x41;0x54;0x41;0x55;0x48;0x89;0xd3;0xe8;0x4a;0x00;0x00;
   0x00;0x48;0x83;0xf8;0xff;0x74;0x3c;0x48;0x89;0xc6;0x48;0x85;
   0xf6;0x74;0x28;0xe8;0xd4;0x03;0x00;0x00;0x48;0x85;0xc0;0x74;
   0x2c;0x49;0x89;0xcc;0x49;0x89;0xd5;0x48;0x89;0xc2;0x48;0x89;
   0xd9;0xe8;0x89;0x00;0x00;0x00;0xe9;0x1b;0x3b;0x00;0x00;0x4c;
   0x89;0xe7;0x4c;0x89;0xee;0xeb;0xd3;0x31;0xd2;0x48;0x89;0xd9;
   0xe8;0x2b;0x64;0x00;0x00;0xeb;0x02;0x31;0xc0;0x41;0x5d;0x41;
   0x5c;0x5b;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_header_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_frame_mc))));;

let HT_DRIVE_EXEC = X86_MK_EXEC_RULE ht_drive_mc;;

let ht_drive_frame = new_definition
 `ht_drive_frame stack =
   (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R12;R13] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))])`;;

let ht_drive_region = new_definition
 `ht_drive_region a bs pc stack <=>
     LENGTH (bs:byte list) < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stack (word 16),16))
        [(word pc,LENGTH ht_drive_mc);(a,LENGTH bs)]`;;

let ht_drive_next = new_definition
 `ht_drive_next a bs pc stack ctx s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 22) /\ read RSP s = stack /\ read RBX s = ctx /\
     read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs`;;

let ht_drive_call = new_definition
 `ht_drive_call a xs k pc stack ctx ret s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 229) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_drive_out = new_definition
 `ht_drive_out pc stack r s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 81) /\ read RSP s = stack /\ read RAX s = r`;;

let ht_drive_route = new_recursive_definition option_RECURSION
 `(ht_drive_route a pc stack ctx NONE s <=> ht_drive_out pc stack (word 0) s) /\
  (ht_drive_route a pc stack ctx (SOME(p:byte#byte list#byte list)) s <=>
     ht_drive_call (word_add a (word 1)) (FST(SND p)) (val(FST p)) pc stack ctx 54 s /\
     read R12 s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read R13 s = word(LENGTH(SND(SND p))) /\
     ht_input s (word_add a (word(2 + LENGTH(FST(SND p))))) (SND(SND p)))`;;

let HT_RECORD_SPANS = prove
 (`!bs c xs rest s a. ht_take_record bs = SOME(c,xs,rest) /\ ht_input s a bs ==>
    ht_input s (word_add a (word 1)) xs /\
    ht_input s (word_add a (word(2 + LENGTH xs))) rest`,
  REWRITE_TAC[HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_input s a bs` THEN
  ASM_REWRITE_TAC[APPEND;HT_INPUT_CONS;HT_INPUT_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
     ARITH_RULE `1 + n + 1 = 2+n`] THEN MESON_TAC[]);;

let HT_RECORD_OPCODE = prove
 (`!bs c xs rest. ht_take_record bs = SOME(c,xs,rest) ==>
         ~(val(word_zx c:int64) = 0)`,
  REWRITE_TAC[HT_TAKE_RECORD;HT_TAKE_LINE;MAP;ALL;ht_print] THEN
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH] THEN ARITH_TAC);;

let ht_export_call = new_definition
 `ht_export_call a xs k pc stack ctx ret s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 14603) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_export_route = new_recursive_definition option_RECURSION
 `(ht_export_route a pc stack ctx NONE s <=> ht_drive_out pc stack (word 0) s) /\
  (ht_export_route a pc stack ctx (SOME(p:byte#byte list#byte list)) s <=>
     ht_export_call (word_add a (word 1)) (FST(SND p)) (val(FST p)) pc stack ctx 54 s /\
     read R12 s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read R13 s = word(LENGTH(SND(SND p))) /\
     ht_input s (word_add a (word(2 + LENGTH(FST(SND p))))) (SND(SND p)))`;;

let ht_outer_call = new_definition
 `ht_outer_call a xs k pc stack ctx ret s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + (if ret = 77 then 25720 else 191)) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_outer_route = new_recursive_definition option_RECURSION
 `(ht_outer_route a pc stack ctx NONE s <=> ht_drive_out pc stack (word 0) s) /\
  (ht_outer_route a pc stack ctx (SOME(p:byte#byte list#byte list)) s <=>
     ht_outer_call (word_add a (word 1)) (FST(SND p)) (val(FST p)) pc stack ctx 54 s /\
     read R12 s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read R13 s = word(LENGTH(SND(SND p))) /\
     ht_input s (word_add a (word(2 + LENGTH(FST(SND p))))) (SND(SND p)))`;;

let HT_DRIVE_EOF = prove
 (`!a pc stack ctx. ht_drive_region a [] pc stack ==>
    ensures x86 (\s. ht_drive_next a [] pc stack ctx s)
                (\s. ht_outer_call a [] 0 pc stack ctx 77 s) (ht_drive_frame stack)`,
  REWRITE_TAC[ht_drive_region;ht_drive_frame;ht_drive_next;ht_outer_call;ALL;
              fst HT_DRIVE_EXEC;SOME_FLAGS;ht_input;LENGTH] THEN
  REPEAT STRIP_TAC THEN X86_SIM_TAC HT_DRIVE_EXEC (1--5));;

let ht_drive_body_spec =
 `!bs a pc stack ctx. ~(bs = []) /\ ht_drive_region a bs pc stack ==>
    ensures x86 (\s. ht_drive_next a bs pc stack ctx s /\ ht_quartet_at pc stack s)
      (\s. ht_outer_route a pc stack ctx (ht_take_record bs) s)
      (ht_drive_frame stack)`;;

let HT_DRIVE_BODY = prove
 (ht_drive_body_spec,
  REWRITE_TAC[ht_drive_region;ht_drive_frame;ht_drive_next;REWRITE_RULE[bytes_loaded;fst HT_QUARTET_EXEC] ht_quartet_at;ALL;
              fst HT_DRIVE_EXEC;SOME_FLAGS;ht_input] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(word(LENGTH(bs:byte list)):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;LENGTH_EQ_NIL];ALL_TAC] THEN
  X86_STEPS_TAC HT_DRIVE_EXEC (1--3) THEN
  HT_QUARTET_CALL_TAC HT_DRIVE_EXEC THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_record_result a (ht_take_record bs) s4` THEN
  MP_TAC(ISPEC `ht_take_record bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `xs:byte list`
      (X_CHOOSE_THEN `rest:byte list` ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ht_record_result;FST;SND;ARITH_RULE `~(54=77)`;ht_outer_route;ht_drive_out;ht_outer_call] THEN
  STRIP_TAC THENL
   [X86_STEPS_TAC HT_DRIVE_EXEC [5;6] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_RECORD_OPCODE) THEN
  X86_STEPS_TAC HT_DRIVE_EXEC (5--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[word_zx] THEN
  MATCH_MP_TAC HT_RECORD_SPANS THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`c:byte`] THEN
  ASM_REWRITE_TAC[ht_input]);;

let ht_drive_resume = new_definition
 `ht_drive_resume a bs pc stack ctx r s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 54) /\ read RSP s = stack /\ read RBX s = ctx /\
     read R12 s = a /\ read R13 s = word(LENGTH bs) /\ ht_input s a bs /\
     read RAX s = r`;;

let HT_DRIVE_FINISH = prove
 (`!pc stack r.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
           read RSP s = stack /\ read RAX s = r)
      (\s. ht_drive_out pc stack r s) (ht_drive_frame stack)`,
  REWRITE_TAC[ht_drive_frame;ht_drive_out;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN X86_SIM_TAC HT_DRIVE_EXEC [1]);;

let ht_drive_saved = new_definition
 `ht_drive_saved stack ra b x y s <=>
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = b /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = x /\
    read (memory :> bytes64 (word_sub stack (word 24))) s = y`;;

let ht_drive_return = new_definition
 `ht_drive_return stack ra b x y r s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\ read RAX s = r`;;

let HT_DRIVE_EXIT = prove
 (`!pc stack ra b x y r.
    ensures x86
      (\s. ht_drive_out pc (word_sub stack (word 24)) r s /\ ht_drive_saved stack ra b x y s)
      (\s. ht_drive_return stack ra b x y r s)
      (MAYCHANGE [RIP;RSP;RBX;R12;R13] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_drive_out;ht_drive_saved;ht_drive_return] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_DRIVE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--4)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_drive_storage = new_definition
 `ht_drive_storage a bs pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 40),40))
        [(word pc,LENGTH ht_drive_mc);(a,LENGTH bs)]`;;

let ht_drive_begin = new_definition
 `ht_drive_begin a bs pc stack ra b x y ctx s <=>
    bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = ctx /\ ht_input s a bs`;;

let ht_drive_init_frame = new_definition
 `ht_drive_init_frame stack =
   (MAYCHANGE [RIP;RSP;RAX;RDI;RBX] ,,
    MAYCHANGE [RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32))])`;;

let ht_drive_start_spec =
 `!bs a pc stack ra b x y ctx. ht_drive_storage a bs pc stack ==>
    ensures x86
      (\s. ht_drive_begin a bs pc stack ra b x y ctx s)
      (\s. ht_drive_saved stack ra b x y s /\
        (if ?body. bs = APPEND ht_magic body
         then ?body. bs = APPEND ht_magic body /\
            ht_drive_next (word_add a (word 11)) body pc (word_sub stack (word 24)) ctx s
         else ht_drive_out pc (word_sub stack (word 24)) (word 0) s))
      (ht_drive_init_frame stack)`;;

let HT_DRIVE_START = prove
 (ht_drive_start_spec,
  REWRITE_TAC[ht_drive_storage;ht_drive_init_frame;ht_drive_begin;ht_drive_saved;
              ht_drive_next;ht_drive_out;ALL;fst HT_DRIVE_EXEC;SOME_FLAGS;ht_input] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_DRIVE_EXEC [i] THEN HT_PAIR_STACK_TAC) (1--5)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `24+8=32`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_drive_mc,HT_DRIVE_EXEC,87,ht_header_mc,REWRITE_RULE[ht_input] HT_HEADER_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`pc + 87`;`word_sub stack (word 32):int64`;`word(pc+13):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_header_result a bs s6` THEN REWRITE_TAC[ht_header_result] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC;X86_STEPS_TAC HT_DRIVE_EXEC [7;8;9] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(val(word_sub (word(LENGTH(bs:byte list) - 11))
                              (word 18446744073709551615):int64) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(bs:byte list) - 11 < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_DRIVE_EXEC [7;8;9] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `body:byte list` ASSUME_TAC) THEN
  EXISTS_TAC `body:byte list` THEN
  UNDISCH_TAC `read (memory :> bytelist (a,LENGTH bs)) s9 = bs` THEN
  ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND;HT_HEADER_LENGTH;LENGTH_APPEND;
                  ARITH_RULE `(11 + n) - 11 = n`] THEN MESON_TAC[]);;
