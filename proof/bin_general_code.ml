(* General matching shares the alpha walk except for entry and free leaves. *)
needs "../../proof/bin_general_env.ml";;

let ht_bin_general_mc = define_assert_from_elf "ht_bin_general_mc" "../bin_general.o"
 ([0x4d;0x89;0xca;0x45;0x31;0xc9;0x89;0xd0;0x48;0xc1;0xe0;0x04;
  0x39;0xd1;0x75;0x0b;0x4c;0x85;0x54;0x07;0x08;0x0f;0x84;0xf1;
  0x00;0x00;0x00;0x44;0x8b;0x1c;0x07;0x41;0x81;0xfb;0x00;0x00;
  0x00;0x60;0x0f;0x82;0xab;0x00;0x00;0x00;0x49;0x81;0xf9;0x00;
  0x00;0x00;0x10;0x0f;0x83;0xc3;0x00;0x00;0x00;0x48;0xc1;0xe1;
  0x04;0x8b;0x14;0x0f;0x45;0x85;0xdb;0x78;0x3c;0x81;0xfa;0x00;
  0x00;0x00;0x60;0x0f;0x82;0xab;0x00;0x00;0x00;0x85;0xd2;0x0f;
  0x88;0xa3;0x00;0x00;0x00;0x8b;0x44;0x07;0x04;0x43;0x89;0x04;
  0xc8;0x8b;0x44;0x0f;0x04;0x43;0x89;0x44;0xc8;0x04;0x89;0xd1;
  0x81;0xe1;0xff;0xff;0xff;0x07;0x44;0x89;0xda;0x81;0xe2;0xff;
  0xff;0xff;0x07;0x49;0x83;0xc1;0x02;0xeb;0x85;0x85;0xd2;0x79;
  0x77;0x47;0x89;0x1c;0xc8;0x43;0x89;0x54;0xc8;0x04;0x4f;0x89;
  0x54;0xc8;0x08;0x41;0x81;0xe3;0xff;0xff;0xff;0x07;0x81;0xe2;
  0xff;0xff;0xff;0x07;0x46;0x8b;0x14;0x9e;0x44;0x3b;0x14;0x96;
  0x75;0x52;0x4f;0x8b;0x54;0xc8;0x08;0x44;0x39;0xda;0x74;0x12;
  0x49;0xc1;0xe3;0x04;0x48;0xc1;0xe2;0x04;0x4e;0x0b;0x54;0x1f;
  0x08;0x4c;0x0b;0x54;0x17;0x08;0x8b;0x54;0x07;0x04;0x8b;0x4c;
  0x0f;0x04;0x49;0x83;0xc1;0x02;0xe9;0x2f;0xff;0xff;0xff;0x81;
  0xca;0x00;0x00;0x00;0x80;0x81;0xc9;0x00;0x00;0x00;0x80;0x4c;
  0x89;0xc8;0x48;0x85;0xc0;0x74;0x14;0x48;0x83;0xe8;0x02;0x41;
  0x39;0x14;0xc0;0x74;0x10;0x41;0x39;0x4c;0xc0;0x04;0x75;0xea;
  0x31;0xc0;0xc3;0xeb;0x33;0x90;0x90;0x90;0x90;0x41;0x39;0x4c;
  0xc0;0x04;0x75;0xf0;0x4d;0x85;0xc9;0x74;0x1d;0x49;0x83;0xe9;
  0x02;0x43;0x8b;0x14;0xc8;0x85;0xd2;0x78;0x0a;0x43;0x8b;0x4c;
  0xc8;0x04;0xe9;0xdf;0xfe;0xff;0xff;0x4f;0x8b;0x54;0xc8;0x08;
  0xeb;0xde;0xb8;0x01;0x00;0x00;0x00;0xc3;0x57;0x56;0x41;0x50;
  0x41;0x51;0x41;0x52;0xe8;0x0f;0x00;0x00;0x00;0x41;0x5a;0x41;
  0x59;0x41;0x58;0x5e;0x5f;0x48;0x85;0xc0;0x74;0xae;0xeb;0xbc] @
  flat (map (map (dest_small_numeral o rand) o dest_list o rhs o concl)
    [ht_bin_leaf_mc]));;

let HT_BIN_GENERAL_EXEC = X86_MK_EXEC_RULE ht_bin_general_mc;;

let HT_GG_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_general_mc ==>
      bytes_loaded s (word(pc+336)) ht_bin_leaf_mc`,
  let body = mk_list(fst(chop_list 336 (dest_list(rhs(concl ht_bin_general_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_general_mc),
     list_mk_comb(`APPEND:byte list->byte list->byte list`,[body;lhs(concl ht_bin_leaf_mc)])),
    REWRITE_TAC[ht_bin_general_mc;ht_bin_leaf_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* Reuse the interface of the corresponding block but prove it against
   the actual bytes and length of this second object. *)
let ht_gg_block th = subst [`ht_bin_general_mc`,`ht_bin_alpha_mc`] (concl th);;

let ht_gg_start =
  REWRITE_TAC[fst HT_BIN_GENERAL_EXEC;HT_BIN_SLOT_RAW;HT_BIN_INDEX_RAW;ht_alpha_regs;
              ht_alpha_slot;SOME_FLAGS;ADD_CLAUSES;ALL;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_gg_steps l = X86_STEPS_TAC HT_BIN_GENERAL_EXEC l;;

let HT_GG_START = prove
 (`!pc mask. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_general_mc /\ read RIP s = word pc /\ read R9 s = mask)
     (\s. read RIP s = word(pc+6) /\ read R9 s = word 0 /\ read R10 s = mask)
     (MAYCHANGE [RIP;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_alpha_finish);;

let HT_GG_SCAN_EMPTY = prove
 (`!pc (m:int32) (n:int32) mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_general_mc /\ read RIP s = word(pc+230) /\
          read RDX s = word_zx m /\ read RCX s = word_zx n /\
          read R9 s = used /\ read R10 s = mask /\ read RAX s = word 0)
     (\s. read R9 s = used /\ read R10 s = mask /\
          read RDX s = word_zx m /\ read RCX s = word_zx n /\ read RIP s = word(pc+308))
     ht_alpha_regs`,
  ht_gg_start THEN ht_gg_steps [1;2;3] THEN ht_alpha_finish);;

let ht_gg_dec r =
  UNDISCH_THEN `~(word_add k (word 2):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_alpha_rules))) THEN
  ht_gg_steps [r] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules);;

let HT_GG_FAIL = prove
 (ht_gg_block HT_ALPHA_FAIL,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_alpha_finish);;

let HT_GG_EQUAL = prove
 (ht_gg_block HT_ALPHA_EQUAL,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_alpha_finish);;

let HT_GG_TEST = prove
 (ht_gg_block HT_ALPHA_TEST,
  ht_gg_start THEN ht_gg_steps (1--4) THEN ht_alpha_split `(j:int32) = i` THENL
   [ht_gg_steps [5;6] THEN ht_alpha_split `word_and (flags:int64) mask = word 0`;
    ALL_TAC] THEN ht_alpha_finish);;

let HT_GG_INSPECT = prove
 (ht_gg_block HT_ALPHA_INSPECT,
  ht_gg_start THEN ht_gg_steps (1--3) THEN
  ht_alpha_split `val(u:int32) < 1610612736` THENL [ht_alpha_finish;ALL_TAC] THEN
  ht_gg_steps [4;5] THEN ht_alpha_split `val(used:int64) < 268435456` THENL
   [ht_gg_steps (6--9) THEN ht_alpha_split `bit 31 (u:int32)`;ALL_TAC] THEN ht_alpha_finish);;

let HT_GG_LEAF = prove
 (ht_gg_block HT_ALPHA_LEAF,
  ht_gg_start THEN ht_gg_steps (1--3) THEN ht_alpha_finish);;

let HT_GG_SCAN_ONE = prove
 (ht_gg_block HT_ALPHA_SCAN_ONE,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_gg_dec 3 THEN
  ht_gg_steps [4;5] THEN ht_alpha_split `(a:int32) = m` THEN
  ht_gg_steps [6;7] THEN ht_alpha_split `(b:int32) = n` THEN ht_alpha_finish);;

let HT_GG_POP_EMPTY = prove
 (ht_gg_block HT_ALPHA_POP_EMPTY,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_alpha_finish);;

let HT_GG_POP_ONE = prove
 (ht_gg_block HT_ALPHA_POP_ONE,
  ht_gg_start THEN ht_gg_steps [1;2] THEN ht_gg_dec 3 THEN
  ht_gg_steps (4--6) THEN ht_alpha_split `bit 31 (a:int32)` THEN
  ht_gg_steps [7;8] THEN ht_alpha_finish);;

let HT_GG_TAG = prove
 (ht_gg_block HT_ALPHA_TAG,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bit 31 (u:int32)` THEN
  ASM_REWRITE_TAC[ht_alpha_agree] THEN ht_gg_start THEN ht_gg_steps [1;2] THENL
   [ht_alpha_split `bit 31 (v:int32)` THEN ht_alpha_finish;
    ht_alpha_split `val(v:int32) < 1610612736` THENL [ht_alpha_finish;ALL_TAC] THEN
    ht_gg_steps [3;4] THEN ht_alpha_split `bit 31 (v:int32)` THEN ht_alpha_finish]);;

let HT_GG_PUSH_APP = prove
 (ht_gg_block HT_ALPHA_APP,
  REWRITE_TAC[ht_alpha_push] THEN ht_gg_start THEN
  ht_gg_steps (1--10) THEN ht_alpha_finish);;

let HT_GG_PUSH_BIND = prove
 (ht_gg_block HT_ALPHA_BIND,
  REWRITE_TAC[ht_alpha_push;ht_alpha_grow;ht_seek_low] THEN ht_gg_start THEN
  ht_gg_steps (1--5) THEN RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules) THEN
  ht_gg_steps (6--8) THEN ht_alpha_split `(tx:int32) = ty` THENL
   [ALL_TAC;ht_alpha_finish] THEN
  ht_gg_steps (9--11) THEN
  ht_alpha_split `word_and (v:int32) (word 134217727) = word_and u (word 134217727)` THENL
   [ht_gg_steps (12--15);ht_gg_steps (12--19)] THEN ht_alpha_finish);;
