(* Start a fresh substitution without clearing the assignment table. *)
needs "../../proof/bin_instance.ml";;

let ht_bin_begin_mc = define_assert_from_elf "ht_bin_begin_mc" "../bin_begin.o"
 [0x8b;0x47;0x18;0xff;0xc0;0x74;0x16;0x48;0x89;0x37;0x31;0xd2;
  0x48;0x89;0x57;0x08;0x48;0x89;0x57;0x10;0x89;0x47;0x18;0x89;
  0x57;0x1c;0x89;0x57;0x20;0xc3];;

let HT_BIN_BEGIN_EXEC = X86_MK_EXEC_RULE ht_bin_begin_mc;;

let HT_BEGIN_RAW = prove
 (`!pc stack ra ctx mask (st:int32).
    nonoverlapping (word pc,LENGTH ht_bin_begin_mc) (ctx,36) /\
    nonoverlapping (stack,8) (ctx,36)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_begin_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [ctx;mask] s /\ read (memory :> bytes32 (word_add ctx (word 24))) s = st)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = word_zx (word_add st (word 1)) /\
          (~(word_add st (word 1) = word 0) ==>
           read (memory :> bytes64 ctx) t = mask /\
           read (memory :> bytes64 (word_add ctx (word 8))) t = word 0 /\
           read (memory :> bytes64 (word_add ctx (word 16))) t = word 0 /\
           read (memory :> bytes32 (word_add ctx (word 24))) t = word_add st (word 1) /\
           read (memory :> bytes32 (word_add ctx (word 28))) t = word 0 /\
           read (memory :> bytes32 (word_add ctx (word 32))) t = word 0))
     (MAYCHANGE [RIP;RSP;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(ctx,36)])`,
  REWRITE_TAC[fst HT_BIN_BEGIN_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIN_BEGIN_EXEC (1--3) THEN
  ht_bin_branch `word_add (st:int32) (word 1) = word 0` THENL
   [X86_STEPS_TAC HT_BIN_BEGIN_EXEC [4];X86_STEPS_TAC HT_BIN_BEGIN_EXEC (4--11)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0;HT_BIN_ADDR]);;

let HT_BEGIN_KEEP = ht_bin_preserve_rule HT_BEGIN_RAW `[(ctx:int64,36)]`;;
