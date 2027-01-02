(* Read a theorem conclusion from the shared node table. *)
needs "../../proof/bin_publish.ml";;

let ht_bin_decompose_mc = define_assert_from_elf "ht_bin_decompose_mc" "../bin_decompose.o"
 [0x89;0xf0;0x48;0xc1;0xe6;0x04;0x8b;0x0c;0x37;0x89;0xca;0xc1;
  0xea;0x1d;0x83;0xfa;0x03;0x75;0x3d;0x81;0xe1;0xff;0xff;0xff;
  0x07;0x48;0xc1;0xe1;0x04;0x44;0x8b;0x04;0x0f;0x44;0x89;0xc2;
  0xc1;0xea;0x1d;0x83;0xfa;0x03;0x75;0x24;0x41;0x81;0xe0;0xff;
  0xff;0xff;0x07;0x49;0xc1;0xe0;0x04;0x42;0x81;0x3c;0x07;0x01;
  0x00;0x00;0x40;0x75;0x0f;0x8b;0x44;0x37;0x04;0x48;0xc1;0xe0;
  0x20;0x8b;0x54;0x0f;0x04;0x48;0x09;0xd0;0xc3];;

let HT_BIN_DECOMPOSE_EXEC = X86_MK_EXEC_RULE ht_bin_decompose_mc;;

let HT_DC_PACK = prove
 (`!(l:int32) (r:int32). word_or (word_shl (word_zx r) 32) (word_zx l):int64 = word_join r l`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let ht_dc_test = new_definition
 `ht_dc_test (u:int32) (v:int32) (w:int32) <=>
     word_ushr u 29 = word 3 /\ word_ushr v 29 = word 3 /\ w = word 1073741825`;;

let ht_dc_steps l = X86_STEPS_TAC HT_BIN_DECOMPOSE_EXEC l;;
let ht_dc_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC (HT_DC_PACK::ht_dc_test::ht_seek_rules);;

let HT_DC_RAW = prove
 (`!pc stack ra nodes i u v w l r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_decompose_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;word_zx i] s /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = r /\
          read (memory :> bytes32 (ht_bin_slot nodes (ht_seek_low u) 0)) s = v /\
          read (memory :> bytes32 (ht_bin_slot nodes (ht_seek_low u) 4)) s = l /\
          read (memory :> bytes32 (ht_bin_slot nodes (ht_seek_low v) 0)) s = w)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = (if ht_dc_test u v w then word_join r l else word_zx i))
     (MAYCHANGE [RIP;RSP;RAX;RSI;RCX;RDX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst HT_BIN_DECOMPOSE_EXEC;C_ARGUMENTS;HT_BIN_SLOT_RAW;ht_seek_low;SOME_FLAGS;
              ADD_CLAUSES] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_dc_steps (1--7) THEN ht_seek_split `word_ushr (u:int32) 29 = word 3` THENL
   [ALL_TAC;ht_dc_steps [8] THEN ht_dc_finish] THEN
  ht_dc_steps [8;9] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_dc_steps (10--14) THEN ht_seek_split `word_ushr (v:int32) 29 = word 3` THENL
   [ALL_TAC;ht_dc_steps [15] THEN ht_dc_finish] THEN
  ht_dc_steps [15;16] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_dc_steps [17;18] THEN ht_seek_split `w:int32 = word 1073741825` THENL
   [ht_dc_steps (19--23);ht_dc_steps [19]] THEN ht_dc_finish);;

let HT_DC_KEEP = ht_bin_preserve_rule HT_DC_RAW `[]:(int64#num)list`;;
