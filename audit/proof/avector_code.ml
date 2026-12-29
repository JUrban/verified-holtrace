(* Check order first, resolve all the names, then tail-call the type
   builder with the resulting ID vector and a Bool key. *)
needs "../../proof/tvargs_known.ml";;

let ht_avector_mc = define_assert_from_elf "ht_avector_mc" "../avector.o"
 ([0x4c;0x89;0xef;0x4c;0x89;0xe6;0xe8;0xac;0x00;0x00;0x00;0x48;
   0x85;0xc0;0x74;0x0a;0xe8;0xeb;0x00;0x00;0x00;0x48;0x85;0xc0;
   0x75;0x01;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tychain_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_ordered_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tvargs_mc))));;

let HT_AVECTOR_EXEC = X86_MK_EXEC_RULE ht_avector_mc;;
let HT_AV_CHAIN_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_avector_mc ht_tychain_mc 27;;
let HT_AV_ORDER_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_avector_mc ht_ordered_mc 183;;
let HT_AV_ARGS_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_avector_mc ht_tvargs_mc 256;;

let HT_AV_OPEN = prove
 (`!pc stack row n. nonoverlapping (word pc,412) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read R13 s = row /\ read R12 s = word n)
     (\s. read RIP s = word(pc+183) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+11) /\
          read RDI s = row /\ read RSI s = word n)
     (ht_va_push stack)`,
  REWRITE_TAC[ht_va_push;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  X86_SIM_TAC HT_AVECTOR_EXEC [1;2;3]);;

let HT_AV_SECOND = prove
 (`!pc stack. nonoverlapping (word pc,412) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word(pc+11) /\
          read RSP s = stack /\ read RAX s = word 1)
     (\s. read RIP s = word(pc+256) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+21))
     (ht_va_push stack)`,
  REWRITE_TAC[ht_va_push;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  X86_SIM_TAC HT_AVECTOR_EXEC [1;2;3]);;

let ht_av_skip = new_definition
 `ht_av_skip = MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AV_DROP = prove
 (`!pc stack ra off. off = 11 \/ off = 21 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_av_skip`,
  REWRITE_TAC[ht_av_skip;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  X86_SIM_TAC HT_AVECTOR_EXEC [1;2;3]);;

let HT_AV_CHAIN = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_avector_mc /\ read RIP s = word(pc+21) /\
          read RSP s = stack /\ read RAX s = word 1)
     (\s. read RIP s = word(pc+27) /\ read RSP s = stack)
     ht_av_skip`,
  REWRITE_TAC[ht_av_skip;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_AVECTOR_EXEC [1;2]);;

let HT_AV_SKIP_KEEP = prove
 (`!s t. ht_av_skip s t ==> ht_chn_regs s t /\ read memory t = read memory s /\
    read RCX t = read RCX s /\ read R11 t = read R11 s`,
  REWRITE_TAC[ht_av_skip;ht_chn_regs] THEN HT_READ_FRAME_TAC);;
