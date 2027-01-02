(* End-of-inference capture test with a private copy of the proved search. *)
needs "../../proof/bin_match_commit.ml";;

let ht_bin_capture_mc = define_assert_from_elf "ht_bin_capture_mc" "../bin_capture.o"
 ([0x48;0x8b;0x06;0x48;0x0b;0x46;0x08;0x48;0x85;0x46;0x10;0x74;
  0x7e;0x49;0x89;0xd1;0x44;0x8b;0x5e;0x20;0x4d;0x85;0xdb;0x74;
  0x72;0x49;0xff;0xcb;0x46;0x8b;0x44;0x9e;0x40;0x44;0x89;0xc0;
  0x48;0xc1;0xe0;0x04;0x48;0x8b;0x54;0x07;0x08;0x48;0x8b;0x06;
  0x48;0x0b;0x46;0x08;0x48;0x85;0xd0;0x74;0xdb;0x8b;0x46;0x18;
  0x42;0x39;0x84;0xc6;0x40;0x00;0x05;0x00;0x75;0x0a;0x46;0x39;
  0x84;0xc6;0x44;0x00;0x05;0x00;0x75;0x38;0x44;0x8b;0x56;0x1c;
  0x4d;0x85;0xd2;0x74;0xbb;0x49;0xff;0xca;0x42;0x8b;0x84;0x96;
  0x40;0x00;0x01;0x00;0x44;0x39;0xc0;0x74;0xeb;0x8b;0x84;0xc6;
  0x44;0x00;0x05;0x00;0x56;0x41;0x53;0x41;0x52;0x89;0xc6;0x31;
  0xc9;0xe8;0x13;0x00;0x00;0x00;0x41;0x5a;0x41;0x5b;0x5e;0x48;
  0x85;0xc0;0x74;0xcc;0x31;0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;
  0xc3] @
 map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bin_seek_mc))));;

let HT_BIN_CAPTURE_EXEC = X86_MK_EXEC_RULE ht_bin_capture_mc;;

let HT_CP_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_capture_mc ==>
      bytes_loaded s (word(pc+145)) ht_bin_seek_mc`,
  let body = mk_list(fst(chop_list 145 (dest_list(rhs(concl ht_bin_capture_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_capture_mc),
     list_mk_comb(`APPEND:byte list->byte list->byte list`,[body;lhs(concl ht_bin_seek_mc)])),
    REWRITE_TAC[ht_bin_capture_mc;ht_bin_seek_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_cp_regs = new_definition
 `ht_cp_regs = MAYCHANGE [RIP;RAX;RDX;R8;R10;R11] ,,
               MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_cp_start =
  REWRITE_TAC[fst HT_BIN_CAPTURE_EXEC;ht_cp_regs;HT_BIN_SLOT_RAW;HT_MM_SLOT;HT_MM_LIST;
              C_ARGUMENTS;SOME_FLAGS;ADD_CLAUSES;ARITH_RULE `327744 + 4 = 327748`] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_cp_steps l = X86_STEPS_TAC HT_BIN_CAPTURE_EXEC l;;

let ht_cp_finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_seek_rules;;

let ht_cp_return offset answer =
  prove(vsubst [mk_small_numeral offset,`off:num`;mk_small_numeral answer,`answer:num`]
   `!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word answer)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   ht_cp_start THEN ht_cp_steps [1;2] THEN ht_cp_finish);;

let HT_CP_FAIL = ht_cp_return 136 0;;
let HT_CP_OK = ht_cp_return 139 1;;

let HT_CP_START = prove
 (`!pc ctx work mask bt av n. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word pc /\
          read RSI s = ctx /\ read RDX s = work /\
          read (memory :> bytes64 ctx) s = mask /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = bt /\
          read (memory :> bytes64 (word_add ctx (word 16))) s = av /\
          read (memory :> bytes32 (word_add ctx (word 32))) s = n)
     (\s. if word_and av (word_or mask bt) = word 0 then read RIP s = word(pc+139)
          else read RIP s = word(pc+20) /\ read R9 s = work /\ read R11 s = word_zx n)
     (MAYCHANGE [RIP;RAX;R9;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_cp_start THEN ht_cp_steps (1--4) THEN
  ht_seek_split `word_and (av:int64) (word_or mask bt) = word 0` THENL
   [ALL_TAC;ht_cp_steps [5;6]] THEN ht_cp_finish);;

let HT_CP_OUTER_END = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+20) /\
          read R11 s = word 0)
     (\s. read RIP s = word(pc+139)) ht_cp_regs`,
  ht_cp_start THEN ht_cp_steps [1;2] THEN ht_cp_finish);;

let HT_CP_INNER_END = prove
 (`!pc k. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+84) /\
          read R11 s = k /\ read R10 s = word 0)
     (\s. read RIP s = word(pc+20) /\ read R11 s = k) ht_cp_regs`,
  ht_cp_start THEN ht_cp_steps [1;2] THEN ht_cp_finish);;
