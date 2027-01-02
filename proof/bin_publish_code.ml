(* Validate capacities and lifetimes before the first store. *)
needs "../../proof/bin_archive.ml";;

let ht_bin_publish_mc = define_assert_from_elf "ht_bin_publish_mc" "../bin_publish.o"
 [0x85;0xd2;0x74;0x36;0x81;0xfe;0xc0;0xff;0xff;0x07;0x73;0x2b;
  0x81;0xf9;0x00;0x00;0x40;0x00;0x72;0x23;0x45;0x85;0xc0;0x74;
  0x09;0x41;0x81;0xf8;0x00;0x00;0x40;0x00;0x72;0x15;0x44;0x89;
  0xc8;0x85;0xc0;0x74;0x19;0x79;0x05;0x25;0xff;0xff;0xff;0x07;
  0x3d;0x00;0x00;0x40;0x00;0x73;0x0b;0x31;0xc0;0xc3;0x81;0xfe;
  0xc0;0xff;0x3f;0x00;0x73;0xf5;0x48;0xc1;0xe6;0x04;0x89;0x0c;
  0x37;0x44;0x89;0x44;0x37;0x04;0x44;0x89;0x4c;0x37;0x08;0xb8;
  0x01;0x00;0x00;0x00;0xc3];;

let HT_BIN_PUBLISH_EXEC = X86_MK_EXEC_RULE ht_bin_publish_mc;;

let ht_pub_ready = new_definition
 `ht_pub_ready (z:int32) (ar:int32) l r h <=>
    if ar = word 0 then val z < 4194240
    else val z < 134217664 /\ ht_bt_perm l r h`;;

let ht_pub_start =
  REWRITE_TAC[fst HT_BIN_PUBLISH_EXEC;HT_BIN_SLOT_RAW;C_ARGUMENTS;SOME_FLAGS;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;
let ht_pub_steps l = X86_STEPS_TAC HT_BIN_PUBLISH_EXEC l;;
let ht_pub_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC
    ([WORD_ZX_0;ht_pub_ready;ht_bt_perm;ht_bh_perm;ht_bin_pers;ht_seek_low] @ ht_seek_rules);;

let ht_pub_handle n =
  ht_pub_steps (n--(n+2)) THEN ht_seek_split `(h:int32) = word 0` THENL
   [ht_pub_finish;ALL_TAC] THEN
  ht_pub_steps [n+3] THEN ht_seek_split `bit 31 (h:int32)` THENL
   [ht_pub_steps (n+4--(n+6)) THEN ht_seek_split `val(word_and (h:int32) (word 134217727)) < 4194304`;
    ht_pub_steps (n+4--(n+5)) THEN ht_seek_split `val (h:int32) < 4194304`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN ht_pub_finish;;

let HT_PUB_TEST = prove
 (`!pc kt z ar l r h.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_publish_mc /\ read RIP s = word pc /\
          C_ARGUMENTS [kt;word_zx z;word_zx ar;word_zx l;word_zx r;word_zx h] s)
     (\t. read RIP t = word(pc + (if ht_pub_ready z ar l r h then 66 else 55)) /\
          read RDI t = kt /\ read RSI t = word_zx z /\ read RCX t = word_zx l /\
          read R8 t = word_zx r /\ read R9 t = word_zx h)
     (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_pub_start THEN ht_pub_steps [1;2] THEN ht_seek_split `(ar:int32) = word 0` THENL
   [ht_pub_steps [3;4] THEN ht_seek_split `val(z:int32) < 4194240` THEN ht_pub_finish;
    ALL_TAC] THEN
  ht_pub_steps [3;4] THEN ht_seek_split `val(z:int32) < 134217664` THENL
   [ALL_TAC;ht_pub_finish] THEN
  ht_pub_steps [5;6] THEN ht_seek_split `val(l:int32) < 4194304` THENL
   [ht_pub_finish;ALL_TAC] THEN
  ht_pub_steps [7;8] THEN ht_seek_split `(r:int32) = word 0` THENL
   [ht_pub_handle 9;ALL_TAC] THEN
  ht_pub_steps [9;10] THEN ht_seek_split `val(r:int32) < 4194304` THENL
   [ht_pub_finish;ht_pub_handle 11]);;

let HT_PUB_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_bin_preserve [] s t /\ read RSP t = read RSP s`,HT_BIN_PRESERVE_TAC);;
