(* Check the candidate term against every enclosing candidate binder.
   Unmarked frames hold pending arguments and never bind a variable. *)
needs "../../proof/bin_capture.ml";;
needs "../../proof/bin_alpha_stack.ml";;

let ht_bin_exclude_mc = define_assert_from_elf "ht_bin_exclude_mc" "../bin_exclude.o"
 ([0x49;0x89;0xd1;0x4d;0x89;0xc2;0x49;0x89;0xcb;0x4d;0x85;0xdb;
  0x74;0x3a;0x49;0x83;0xeb;0x02;0x47;0x8b;0x44;0xda;0x04;0x45;
  0x85;0xc0;0x79;0xed;0x41;0x81;0xe0;0xff;0xff;0xff;0x07;0x44;
  0x89;0xc0;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x54;0x07;0x08;0x56;
  0x41;0x52;0x41;0x53;0x31;0xc9;0xe8;0x13;0x00;0x00;0x00;0x41;
  0x5b;0x41;0x5a;0x5e;0x48;0x85;0xc0;0x74;0xc4;0x31;0xc0;0xc3;
  0xb8;0x01;0x00;0x00;0x00;0xc3] @
 map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bin_seek_mc))));;

let HT_BIN_EXCLUDE_EXEC = X86_MK_EXEC_RULE ht_bin_exclude_mc;;

let HT_EX_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_exclude_mc ==>
      bytes_loaded s (word(pc+78)) ht_bin_seek_mc`,
  let body = mk_list(fst(chop_list 78 (dest_list(rhs(concl ht_bin_exclude_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_exclude_mc),
     list_mk_comb(`APPEND:byte list->byte list->byte list`,[body;lhs(concl ht_bin_seek_mc)])),
    REWRITE_TAC[ht_bin_exclude_mc;ht_bin_seek_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_ex_start =
  REWRITE_TAC[fst HT_BIN_EXCLUDE_EXEC;ht_alpha_slot;HT_BIN_SLOT_RAW;
              C_ARGUMENTS;SOME_FLAGS;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_ex_steps l = X86_STEPS_TAC HT_BIN_EXCLUDE_EXEC l;;

let ht_ex_finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC (ht_seek_low::ht_alpha_rules);;

let ht_ex_return offset answer =
  prove(vsubst [mk_small_numeral offset,`off:num`;mk_small_numeral answer,`answer:num`]
   `!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word answer)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   ht_ex_start THEN ht_ex_steps [1;2] THEN ht_ex_finish);;

let HT_EX_FAIL = ht_ex_return 69 0;;
let HT_EX_OK = ht_ex_return 72 1;;


let HT_EX_START = prove
 (`!pc work base used. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word pc /\
          read RDX s = work /\ read R8 s = base /\ read RCX s = used)
     (\s. read RIP s = word(pc+9) /\ read R9 s = work /\ read R10 s = base /\ read R11 s = used)
     (MAYCHANGE [RIP;R9;R10;R11] ,, MAYCHANGE [events])`,
  ht_ex_start THEN ht_ex_steps [1;2;3] THEN ht_ex_finish);;

let HT_EX_EMPTY = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+9) /\
          read R11 s = word 0)
     (\s. read RIP s = word(pc+72))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_ex_start THEN ht_ex_steps [1;2] THEN ht_ex_finish);;

let HT_EX_STEP = prove
 (`!pc base k a. ~(word_add k (word 2):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+9) /\
          read R10 s = base /\ read R11 s = word_add k (word 2) /\
          read (memory :> bytes32 (ht_alpha_slot base k 4)) s = a)
     (\s. read R11 s = k /\ read R8 s = word_zx a /\
          read RIP s = word(pc+(if bit 31 a then 28 else 9)))
     (MAYCHANGE [RIP;R8;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_ex_start THEN ht_ex_steps [1;2] THEN
  UNDISCH_THEN `~(word_add k (word 2):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_alpha_rules))) THEN
  ht_ex_steps [3] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules) THEN
  ht_ex_steps (4--6) THEN ht_alpha_split `bit 31 (a:int32)` THEN ht_ex_finish);;

let HT_EX_LOOKUP = prove
 (`!pc nodes a f. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+28) /\
          read RDI s = nodes /\ read R8 s = word_zx a /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low a) 8)) s = f)
     (\s. read RIP s = word(pc+47) /\ read R8 s = word_zx (ht_seek_low a) /\ read RDX s = f)
     (MAYCHANGE [RIP;R8;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_seek_low] THEN ht_ex_start THEN ht_ex_steps [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules) THEN ht_ex_steps [4] THEN ht_ex_finish);;
