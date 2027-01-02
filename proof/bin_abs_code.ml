(* The guard and the fallback are the exact previously audited lists. *)
needs "../../proof/bin_filter.ml";;

let ht_bin_abs_mc = define_assert_from_elf "ht_bin_abs_mc" "../bin_abs.o"
 (map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bin_guard_mc))) @
  [0x8b;0x44;0x24;0x08;0x25;0xff;0xff;0xff;0x7f;0x3b;0x44;0x24;
   0x0c;0x0f;0x83;0xb6;0x00;0x00;0x00;0x48;0xc1;0xe0;0x04;0x83;
   0x3c;0x02;0x04;0x0f;0x85;0xa8;0x00;0x00;0x00;0x44;0x8b;0x14;
   0x8e;0x44;0x39;0x54;0x02;0x08;0x0f;0x85;0x99;0x00;0x00;0x00;
   0x46;0x8b;0x14;0x86;0x44;0x39;0x54;0x02;0x0c;0x0f;0x85;0x8a;
   0x00;0x00;0x00;0x48;0x89;0xca;0x48;0xc1;0xe2;0x04;0x8b;0x04;
   0x17;0xc1;0xe8;0x1d;0x83;0xf8;0x01;0x75;0x78;0x48;0x8b;0x54;
   0x17;0x08;0x4d;0x89;0xc2;0x49;0xc1;0xe2;0x04;0x4e;0x8b;0x54;
   0x17;0x08;0x49;0x85;0xd2;0x74;0x37;0x83;0x7c;0x24;0x08;0x00;
   0x78;0x30;0x56;0x41;0x50;0x41;0x51;0x4c;0x89;0xc6;0x45;0x31;
   0xc0;0x4c;0x8b;0x4c;0x24;0x28;0xe8;0x49;0x00;0x00;0x00;0x41;
   0x59;0x41;0x58;0x5e;0x4d;0x89;0xc2;0x49;0xc1;0xe2;0x04;0x4e;
   0x8b;0x54;0x17;0x08;0x85;0xc0;0x75;0x06;0x48;0xf7;0xd2;0x49;
   0x21;0xd2;0x8b;0x44;0x24;0x08;0x25;0xff;0xff;0xff;0x7f;0x42;
   0x89;0x04;0x8e;0x49;0xc1;0xe1;0x04;0x81;0xc9;0x00;0x00;0x00;
   0x80;0x42;0x89;0x0c;0x0f;0x46;0x89;0x44;0x0f;0x04;0x4e;0x89;
   0x54;0x0f;0x08;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3] @
  map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bin_seek_mc))));;

let HT_BIN_ABS_EXEC = X86_MK_EXEC_RULE ht_bin_abs_mc;;

let HT_BIN_ABS_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_abs_mc ==>
      bytes_loaded s (word pc) ht_bin_guard_mc /\
      bytes_loaded s (word(pc+319)) ht_bin_seek_mc`,
  let code = dest_list(rhs(concl ht_bin_abs_mc)) in
  let body = mk_list(fst(chop_list 204 (snd(chop_list 115 code))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_abs_mc),
     list_mk_comb(`APPEND:byte list->byte list->byte list`,
       [lhs(concl ht_bin_guard_mc);list_mk_comb(`APPEND:byte list->byte list->byte list`,
          [body;lhs(concl ht_bin_seek_mc)])])),
    REWRITE_TAC[ht_bin_abs_mc;ht_bin_guard_mc;ht_bin_seek_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;fst HT_BIN_GUARD_EXEC;LENGTH;
              GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_abs_index = new_definition
 `ht_abs_index (a:int32) = word_and a (word 2147483647)`;;

let ht_abs_ok = new_definition
 `ht_abs_ok (k:int32) (limit:int32) (op:int32) a b tx ty (head:int32) <=>
    val(ht_abs_index k) < val limit /\ op = word 4 /\
    (a:int32) = tx /\ (b:int32) = ty /\ word_ushr head 29 = word 1`;;

let ht_abs_short = new_definition
 `ht_abs_short (k:int32) (fx:int64) fy <=>
    word_and fy fx = word 0 \/ bit 31 k`;;

let ht_abs_test_spec =
 `!pc stack ra nodes nt types x y (z:int32) k limit op a b tx ty head fx fy.
   ensures x86
    (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
         read RIP s = word(pc+115) /\ read RSP s = stack /\
         read (memory :> bytes64 stack) s = ra /\
         C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx y;word_zx z] s /\
         read (memory :> bytes32 (word_add stack (word 8))) s = k /\
         read (memory :> bytes32 (word_add stack (word 12))) s = limit /\
         read (memory :> bytes32 (ht_bin_index nt x)) s = tx /\
         read (memory :> bytes32 (ht_bin_index nt y)) s = ty /\
         read (memory :> bytes32 (ht_bin_slot types (ht_abs_index k) 0)) s = op /\
         read (memory :> bytes32 (ht_bin_slot types (ht_abs_index k) 8)) s = a /\
         read (memory :> bytes32 (ht_bin_slot types (ht_abs_index k) 12)) s = b /\
         read (memory :> bytes32 (ht_bin_slot nodes x 0)) s = head /\
         read (memory :> bytes64 (ht_bin_slot nodes x 8)) s = fx /\
         read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy)
    (\s. if ht_abs_ok k limit op a b tx ty head then
           read RIP s = word(pc + (if ht_abs_short k fx fy then 273 else 225)) /\
           read RSP s = stack /\
           C_ARGUMENTS [nodes;nt;fx;word_zx x;word_zx y;word_zx z] s /\ read R10 s = fy
         else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
    (MAYCHANGE [RIP;RSP;RAX;RDX;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_abs_start =
  REWRITE_TAC[fst HT_BIN_ABS_EXEC;SOME_FLAGS;C_ARGUMENTS;HT_BIN_SLOT_RAW;
              HT_BIN_INDEX_RAW;ADD_CLAUSES;ht_abs_index] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_abs_finish =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC([ht_abs_ok;ht_abs_short;ht_abs_index;WORD_SUB_0] @ ht_bin_guard_simp);;

let ht_abs_check i j cond =
  X86_STEPS_TAC HT_BIN_ABS_EXEC (i--j) THEN ht_bin_branch cond THENL
   [ALL_TAC; X86_STEPS_TAC HT_BIN_ABS_EXEC [j+1;j+2] THEN ht_abs_finish];;

let HT_BIN_ABS_TEST = prove
 (ht_abs_test_spec,
  ht_abs_start THEN
  ht_abs_check 1 4 `val(word_and (k:int32) (word 2147483647)) < val(limit:int32)` THEN
  ht_abs_check 5 7 `(op:int32) = word 4` THEN
  ht_abs_check 8 10 `(a:int32) = tx` THEN
  ht_abs_check 11 13 `(b:int32) = ty` THEN
  ht_abs_check 14 19 `word_ushr (head:int32) 29 = word 1` THEN
  X86_STEPS_TAC HT_BIN_ABS_EXEC (20--25) THEN
  ht_bin_branch `word_and (fy:int64) fx = word 0` THENL
   [ht_abs_finish; X86_STEPS_TAC HT_BIN_ABS_EXEC [26;27] THEN
    ht_bin_branch `bit 31 (k:int32)` THEN ht_abs_finish]);;
