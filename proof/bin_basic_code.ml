(* REFL, ASM and BETA with an embedded theorem writer and equation reader. *)
needs "../../proof/bin_decompose.ml";;

let ht_bin_basic_mc = define_assert_from_elf "ht_bin_basic_mc" "../bin_basic.o"
 ([0x4c;0x89;0xc0;0x48;0xc1;0xe8;0x20;0x85;0xc9;0x74;0x71;0x81;
  0xf9;0x00;0x00;0x40;0x00;0x41;0x0f;0x42;0xc0;0x39;0xc1;0x73;
  0x63;0x49;0x89;0xd2;0x4d;0x89;0xcb;0x45;0x31;0xc9;0x48;0x89;
  0xca;0x48;0xc1;0xea;0x20;0x89;0xc9;0x83;0xfa;0x09;0x74;0x4f;
  0x83;0xfa;0x0a;0x74;0x4f;0x83;0xfa;0x0b;0x75;0x42;0x48;0x89;
  0xc8;0x48;0xc1;0xe0;0x04;0x8b;0x14;0x07;0x89;0xd6;0xc1;0xee;
  0x1d;0x83;0xfe;0x03;0x75;0x2e;0x81;0xe2;0xff;0xff;0xff;0x07;
  0x48;0xc1;0xe2;0x04;0x44;0x8b;0x04;0x17;0x44;0x89;0xc6;0xc1;
  0xee;0x1d;0x83;0xfe;0x04;0x75;0x15;0x41;0x81;0xe0;0xff;0xff;
  0xff;0x07;0x44;0x3b;0x44;0x07;0x04;0x75;0x07;0x44;0x8b;0x44;
  0x17;0x04;0xeb;0x29;0x31;0xc0;0xc3;0x41;0x89;0xc8;0xeb;0x21;
  0x83;0x3c;0x8e;0x00;0x75;0xf2;0x41;0x89;0xc9;0x41;0x81;0xc9;
  0x00;0x00;0x00;0x80;0x48;0x89;0xce;0xe8;0x6f;0x00;0x00;0x00;
  0x89;0xc1;0x49;0x89;0xc0;0x49;0xc1;0xe8;0x20;0x4c;0x89;0xd7;
  0x44;0x89;0xde;0x4c;0x89;0xda;0x48;0xc1;0xea;0x20] @
  flat (map (map (dest_small_numeral o rand) o dest_list o rhs o concl)
    [ht_bin_publish_mc;ht_bin_decompose_mc]));;

let HT_BIN_BASIC_EXEC = X86_MK_EXEC_RULE ht_bin_basic_mc;;

let HT_BR_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_basic_mc ==>
      bytes_loaded s (word(pc+178)) ht_bin_publish_mc /\
      bytes_loaded s (word(pc+267)) ht_bin_decompose_mc`,
  let body = mk_list(fst(chop_list 178 (dest_list(rhs(concl ht_bin_basic_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_basic_mc),
     end_itlist (fun a b -> list_mk_comb(`APPEND:byte list->byte list->byte list`,[a;b]))
       (body::map (lhs o concl) [ht_bin_publish_mc;ht_bin_decompose_mc])),
    REWRITE_TAC[ht_bin_basic_mc;ht_bin_publish_mc;ht_bin_decompose_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;
     fst HT_BIN_PUBLISH_EXEC;LENGTH;GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_br_start =
  REWRITE_TAC[fst HT_BIN_BASIC_EXEC;C_ARGUMENTS;HT_BIN_SLOT_RAW;HT_BIN_INDEX_RAW;SOME_FLAGS;
              ht_seek_low;ht_seek_mark;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;
let ht_br_steps l = X86_STEPS_TAC HT_BIN_BASIC_EXEC l;;
let ht_br_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC
    ([ht_bp_live;WORD_ZX_0;HT_BIN_PACK] @ ht_seek_rules);;

let HT_BR_ROUTE = prove
 (`!pc nodes nt kt (kind:int32) i n p (ar:int32) (z:int32).
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word pc /\
          C_ARGUMENTS [nodes;nt;kt;word_join kind i;word_join p n;word_join ar z] s)
     (\t. if ht_bp_live n p i then
           read RDI t = nodes /\ read RSI t = nt /\ read R10 t = kt /\ read R11 t = word_join ar z /\
           read RCX t = word_zx i /\ read R9 t = word 0 /\
           (if kind = word 9 then read RIP t = word(pc+165) /\ read R8 t = word_zx i
            else if kind = word 10 then read RIP t = word(pc+132)
            else if kind = word 11 then read RIP t = word(pc+58)
            else read RIP t = word(pc+124))
          else read RIP t = word(pc+124))
     (MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_br_start THEN ht_br_steps (1--4) THEN ht_seek_split `(i:int32) = word 0` THENL
   [ht_br_finish;ALL_TAC] THEN ht_br_steps (5--8) THEN
  ht_seek_split `val(i:int32) < val(if val i < 4194304 then n:int32 else p)` THENL
   [ALL_TAC;ht_br_finish] THEN
  ht_br_steps (9--16) THEN ht_seek_split `kind:int32 = word 9` THENL
   [ht_br_steps [17;18] THEN ht_br_finish;ALL_TAC] THEN
  ht_br_steps [17;18] THEN ht_seek_split `kind:int32 = word 10` THENL
   [ht_br_finish;ALL_TAC] THEN
  ht_br_steps [19;20] THEN ht_seek_split `kind:int32 = word 11` THEN ht_br_finish);;
