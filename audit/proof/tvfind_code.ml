(* The scanner reads canonical type keys from low to high IDs. Only
   tag one permits descent into the interned suffix dictionary. *)
needs "../../proof/defhead_name.ml";;
needs "../../proof/ordered.ml";;

let ht_tvfind_mc = define_assert_from_elf "ht_tvfind_mc" "../tvfind.o"
  [0x31;0xc0;0x48;0x85;0xd2;0x74;0x52;0x48;0xff;0xc0;0x4c;0x8b;
   0x0e;0x49;0x0f;0xba;0xe1;0x3e;0x73;0x3c;0x49;0xc1;0xe9;0x1f;
   0x41;0x81;0xe1;0xff;0xff;0xff;0x7f;0x49;0x89;0xca;0x4d;0x89;
   0xc3;0x4d;0x85;0xdb;0x74;0x21;0x4d;0x85;0xc9;0x74;0x21;0x49;
   0xff;0xc9;0x49;0xc1;0xe1;0x04;0x4e;0x8b;0x0c;0x0f;0x45;0x3a;
   0x0a;0x75;0x11;0x49;0xc1;0xe9;0x08;0x49;0xff;0xc2;0x49;0xff;
   0xcb;0xeb;0xda;0x4d;0x85;0xc9;0x74;0x0b;0x48;0x83;0xc6;0x10;
   0x48;0xff;0xca;0xeb;0xa9;0x31;0xc0;0xc3];;

let HT_TVFIND_EXEC = X86_MK_EXEC_RULE ht_tvfind_mc;;

let ht_tf_fetch = new_definition
 `ht_tf_fetch = MAYCHANGE [RIP;RAX;R9;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tf_cursor = new_definition
 `ht_tf_cursor = MAYCHANGE [RIP;R9;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_tf_base = new_definition
 `ht_tf_base s t <=>
    read memory t = read memory s /\ read RSP t = read RSP s /\ ht_chn_regs s t /\
    read RDI t = read RDI s /\ read RCX t = read RCX s /\ read R8 t = read R8 s`;;

let ht_tf_saved = new_definition
 `ht_tf_saved s t <=>
    ht_tf_base s t /\ read RSI t = read RSI s /\ read RDX t = read RDX s`;;

let ht_tf_inner = new_definition
 `ht_tf_inner s t <=> ht_tf_saved s t /\ read RAX t = read RAX s`;;

let ht_tf_frames = [ht_tf_inner;ht_tf_saved;ht_tf_base;ht_chn_regs];;

let HT_TF_FETCH_KEEP = prove
 (`!s t. ht_tf_fetch s t ==> ht_tf_saved s t`,
  REWRITE_TAC (ht_tf_fetch::ht_tf_frames) THEN HT_READ_FRAME_TAC);;

let HT_TF_CURSOR_KEEP = prove
 (`!s t. ht_tf_cursor s t ==> ht_tf_inner s t`,
  REWRITE_TAC (ht_tf_cursor::ht_tf_frames) THEN HT_READ_FRAME_TAC);;

let ht_tf_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_TVFIND_EXEC [n];;

let HT_TF_START = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word pc)
     (\s. read RIP s = word(pc+2) /\ read RAX s = word 0) ht_tf_fetch`,
  REWRITE_TAC[ht_tf_fetch;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_TVFIND_EXEC [1]);;

let HT_TF_EMPTY = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+2) /\ read RDX s = word 0)
     (\s. read RIP s = word(pc+91) /\ read RAX s = word 0) ht_tf_fetch`,
  REWRITE_TAC[ht_tf_fetch;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_TVFIND_EXEC (1--3));;

let ht_tf_fetch_spec =
 `!pc ptr a len w j n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+2) /\
          read RSI s = ptr /\ read RDX s = word(SUC n) /\ read RAX s = word j /\
          read RCX s = a /\ read R8 s = word len /\ read (memory :> bytes64 ptr) s = w)
     (\s. read RAX s = word(SUC j) /\
          (if bit 62 w then read RIP s = word(pc+37) /\ read R9 s = ht_hi31 w /\
                            read R10 s = a /\ read R11 s = word len
           else read RIP s = word(pc+80))) ht_tf_fetch`;;

let HT_TF_FETCH = prove
 (ht_tf_fetch_spec,
  REWRITE_TAC[ht_tf_fetch;SOME_FLAGS;ht_hi31;ht_lo31] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TVFIND_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_TVFIND_EXEC (2--5) THEN ht_tf_branch `bit 62 (w:int64)` 6 THENL
   [X86_STEPS_TAC HT_TVFIND_EXEC (7--10);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD]);;

let HT_TF_END = prove
 (`!pc i. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+37) /\
          read R11 s = word 0 /\ read R9 s = i)
     (\s. read RIP s = word(pc + (if i = word 0 then 91 else 80))) ht_tf_cursor`,
  REWRITE_TAC[ht_tf_cursor;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TVFIND_EXEC (1--3) THEN ht_tf_branch `i:int64 = word 0` 4 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TF_SHORT = prove
 (`!pc n. SUC n < 2 EXP 64 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+37) /\
          read R11 s = word(SUC n) /\ read R9 s = word 0)
     (\s. read RIP s = word(pc+80)) ht_tf_cursor`,
  REWRITE_TAC[ht_tf_cursor;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TVFIND_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_TVFIND_EXEC [2;3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tf_step_spec =
 `!pc nb i p n w c. SUC n < 2 EXP 64 /\ ~(i = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+37) /\
          read R11 s = word(SUC n) /\ read R9 s = i /\ read RDI s = nb /\ read R10 s = p /\
          read (memory :> bytes64 (ht_key_addr nb i)) s = w /\ read (memory :> bytes8 p) s = c)
     (\s. if word_zx w:byte = c then
            read RIP s = word(pc+37) /\ read R9 s = word_ushr w 8 /\
            read R10 s = word_add p (word 1) /\ read R11 s = word n
          else read RIP s = word(pc+80)) ht_tf_cursor`;;

let HT_TF_STEP = prove
 (ht_tf_step_spec,
  REWRITE_TAC[ht_tf_cursor;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TVFIND_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_TVFIND_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(i:int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_TVFIND_EXEC (4--8) THEN RULE_ASSUM_TAC(REWRITE_RULE[HT_DH_BYTE]) THEN
  ht_tf_branch `word_zx (w:int64):byte = c` 9 THENL [X86_STEPS_TAC HT_TVFIND_EXEC (10--13);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let ht_tf_preserve h = ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE ht_tf_frames h);;

let ht_tf_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC ht_tf_frames;;

let ht_tf_name_spec =
 `!xs pc nb names p i name.
    LENGTH xs < 2 EXP 64 /\ ht_suffix names (val i) name ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+37) /\
          read R11 s = word(LENGTH xs) /\ read R9 s = i /\ read RDI s = nb /\ read R10 s = p /\
          ht_dh_names nb names s /\ ht_input s p xs)
     (\s. read RIP s = word(pc+80) \/ read RIP s = word(pc+91) /\ MAP val xs = ht_text name)
     ht_tf_inner`;;

let HT_TF_NAME = prove
 (ht_tf_name_spec,
  LIST_INDUCT_TAC THENL [ALL_TAC;FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;HT_INPUT_CONS] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`i:int64`] HT_TF_END) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_tf_preserve o MATCH_MP HT_TF_CURSOR_KEEP)) THEN
    ASM_CASES_TAC `i:int64 = word 0` THEN ht_tf_pass THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_suffix;ASSUME `i:int64 = word 0`;VAL_WORD_0]) THEN
    ASM_REWRITE_TAC[ht_text;MAP];ALL_TAC] THEN
  ASM_CASES_TAC `i:int64 = word 0` THENL
   [MP_TAC(SPECL [`pc:num`;`LENGTH(t:byte list)`] HT_TF_SHORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_tf_preserve o MATCH_MP HT_TF_CURSOR_KEEP)) THEN
    ht_tf_pass;ALL_TAC] THEN
  let w = `read (memory :> bytes64 (ht_key_addr nb i)) s` in
  SUBGOAL_THEN `ht_namekey names (read (memory :> bytes64 (ht_key_addr nb i)) s) name` MP_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_dh_names;ht_suffix;VAL_EQ_0]) THEN ASM_MESON_TAC[];
    DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_DH_UNPACK)] THEN
  MP_TAC(SPECL [`pc:num`;`nb:int64`;`i:int64`;`p:int64`;`LENGTH(t:byte list)`;w;`h:byte`] HT_TF_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_tf_preserve o MATCH_MP HT_TF_CURSOR_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_tf_pass] THEN
  SUBGOAL_THEN `val(h:byte) = ht_ascii c` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DH_OCTET THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`nb:int64`;`names:num->string->bool`;
      `word_add p (word 1):int64`;`word_ushr (read (memory :> bytes64 (ht_key_addr nb i)) s) 8`;`cs:string`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [(let mem = ht_dh_names::ht_mf_mem in RULE_ASSUM_TAC (REWRITE_RULE mem) THEN ASM_REWRITE_TAC mem);
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tf_preserve) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_tf_pass THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_text]) THEN ASM_REWRITE_TAC[ht_text;MAP]]);;

let ht_tf_next = new_definition
 `ht_tf_next = MAYCHANGE [RIP;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_TF_NEXT_KEEP = prove
 (`!s t. ht_tf_next s t ==> ht_tf_base s t /\ read RAX t = read RAX s`,
  REWRITE_TAC (ht_tf_next::ht_tf_frames) THEN HT_READ_FRAME_TAC);;

let HT_TF_NEXT = prove
 (`!pc ptr n. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+80) /\
          read RSI s = ptr /\ read RDX s = word(SUC n))
     (\s. read RIP s = word(pc+2) /\ read RSI s = word_add ptr (word 16) /\ read RDX s = word n)
     ht_tf_next`,
  REWRITE_TAC[ht_tf_next;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TVFIND_EXEC (1--3) THEN
  CONV_TAC WORD_RULE);;

let ht_tf_ret = new_definition
 `ht_tf_ret = MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events]`;;

let HT_TF_RET_KEEP = prove
 (`!s t. ht_tf_ret s t ==> read memory t = read memory s /\ ht_chn_regs s t`,
  REWRITE_TAC[ht_tf_ret;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let HT_TF_RETURN = prove
 (`!pc stack ra i. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvfind_mc /\ read RIP s = word(pc+91) /\ read RAX s = i /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = i)
     ht_tf_ret`,
  REWRITE_TAC[ht_tf_ret] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TVFIND_EXEC [1]);;
