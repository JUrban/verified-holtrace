(* The continuation takes its three saved arguments straight to
   ht_startup. The backend preserves R12, carrying the checked count. *)
needs "x86/proofs/base.ml";;

let ht_scale_relay_mc = define_assert_from_elf "ht_scale_relay_mc" "../scale_relay.o"
 [0x48;0x85;0xc0;0x74;0x11;0x48;0x89;0xdf;0x4c;0x89;0xe6;0x4c;
  0x89;0xea;0x49;0x89;0xc4;0xe9;0x2d;0x02;0x00;0x00;0xc3];;

let HT_SCALE_RELAY_EXEC = X86_MK_EXEC_RULE ht_scale_relay_mc;;

let HT_SCALE_STOP = prove
 (`!pc ra stack.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_scale_relay_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = word 0)
      (MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN X86_SIM_TAC HT_SCALE_RELAY_EXEC (1--3));;

let HT_SCALE_JUMP = prove
 (`!pc a size ctx count stack m.
    ~(val count = 0) ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_scale_relay_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read memory s = m /\
           read RBX s = a /\ read R12 s = size /\ read R13 s = ctx /\
           read RAX s = count)
      (\s. read RIP s = word(pc+579) /\ read RSP s = stack /\ read memory s = m /\
           read RDI s = a /\ read RSI s = size /\ read RDX s = ctx /\
           read RBX s = a /\ read R12 s = count /\ read R13 s = ctx)
      (MAYCHANGE [RIP;RDI;RSI;RDX;R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN X86_SIM_TAC HT_SCALE_RELAY_EXEC (1--7));;
