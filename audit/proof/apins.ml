(* The name comparison uses only the first two fields of each
   manifest row and runs on the two slices decoded by A. *)
needs "../outer-proof/tylookup.ml";;
needs "../../proof/manifest_fresh.ml";;
needs "../outer-proof/drows.ml";;

let ht_apins_mc = define_assert_from_elf "ht_apins_mc" "../apins.o"
  [0x48;0x83;0xf9;0x02;0x72;0x2a;0xb9;0x02;0x00;0x00;0x00;0x4c;
   0x8b;0x56;0x08;0x4c;0x39;0x52;0x08;0x75;0x1b;0x48;0x8b;0x3e;
   0x4c;0x8b;0x0a;0x4d;0x85;0xd2;0x74;0x13;0x49;0xff;0xca;0x4e;
   0x0f;0xb6;0x1c;0x17;0x47;0x3a;0x1c;0x11;0x75;0x02;0xeb;0xeb;
   0x31;0xc0;0xc3;0x48;0x83;0xc6;0x10;0x48;0x83;0xc2;0x30;0x48;
   0xff;0xc9;0x75;0xcb;0xb8;0x01;0x00;0x00;0x00;0xc3];;

let HT_APINS_EXEC = X86_MK_EXEC_RULE ht_apins_mc;;

let HT_AN_ZERO = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\
          read RIP s = word(pc+27) /\ read R10 s = word 0)
     (\s. read RIP s = word(pc+51))
     ht_tlu_bytes`,
  REWRITE_TAC[ht_tlu_bytes;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_APINS_EXEC [1;2]);;

let HT_AN_CHAR = prove
 (`!pc a b x y n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\
          read RIP s = word(pc+27) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word(SUC n) /\
          read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x /\
          read (memory :> bytes8 (word_add b (word (1 * val (word n:int64))))) s = y)
     (\s. if x = y then read RIP s = word(pc+27) /\ read R10 s = word n
          else read RIP s = word(pc+48))
     ht_tlu_bytes`,
  ht_tlu_char_tac HT_APINS_EXEC);;

let HT_AN_NAME = prove
 (`!n xs ys pc a b.
    LENGTH xs = n /\ LENGTH ys = n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\
          read RIP s = word(pc+27) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word n /\
          ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+48) /\ ~(xs = ys) \/ read RIP s = word(pc+51) /\ xs = ys)
     ht_tlu_inner`,
  ht_tlu_name_tac HT_AN_ZERO HT_AN_CHAR);;

let ht_an_saved = new_definition
 `ht_an_saved s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read R8 t = read R8 s /\ read memory t = read memory s`;;

let ht_an_frame = new_definition
 `ht_an_frame =
    MAYCHANGE [RIP;R10;R9;RDI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_an_same = new_definition
 `ht_an_same s t <=>
    ht_an_saved s t /\ read RSP t = read RSP s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s`;;

let HT_AN_FRAME = prove
 (`!s t. ht_an_frame s t ==> ht_an_same s t`,
  REWRITE_TAC[ht_an_frame;ht_an_same;ht_an_saved] THEN HT_READ_FRAME_TAC);;

let ht_an_keep th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_an_same;ht_an_saved] th);;

let ht_an_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_an_same;ht_an_saved];;

let HT_AN_HEAD = prove
 (`!pc p q a b m l. m < 2 EXP 64 /\ l < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+11) /\
          read RSI s = q /\ read RDX s = p /\
          read (memory :> bytes64 q) s = a /\
          read (memory :> bytes64 (word_add q (word 8))) s = word m /\
          read (memory :> bytes64 p) s = b /\
          read (memory :> bytes64 (word_add p (word 8))) s = word l)
     (\s. read RIP s = word(pc+48) \/
          read RIP s = word(pc+27) /\ read RDI s = a /\ read R9 s = b /\ read R10 s = word m /\ l = m)
     ht_an_frame`,
  REWRITE_TAC[ht_an_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub (word l) (word m):int64) = 0 <=> l = m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_APINS_EXEC [1;2] THEN
  ASM_CASES_TAC `l:num = m` THEN FIRST_X_ASSUM (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_APINS_EXEC [3] THENL [X86_STEPS_TAC HT_APINS_EXEC [4;5];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_an_field = new_definition
 `ht_an_field p a xs s <=>
    read (memory :> bytes64 p) s = a /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH xs) /\ ht_input s a xs`;;

let HT_AN_ROW = prove
 (`!pc p q a b xs ys. LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+11) /\
          read RSI s = q /\ read RDX s = p /\ ht_an_field q a xs s /\ ht_an_field p b ys s)
     (\s. read RIP s = word(pc+48) \/ read RIP s = word(pc+51) /\ xs = ys)
     ht_an_same`,
  REWRITE_TAC[ensures;ht_an_field] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`q:int64`;`a:int64`;`b:int64`;
    `LENGTH(xs:byte list)`;`LENGTH(ys:byte list)`] HT_AN_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ht_an_keep o MATCH_MP HT_AN_FRAME)) THEN STRIP_TAC THENL [ht_an_pass;ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`xs:byte list`;`ys:byte list`;`pc:num`;`a:int64`;`b:int64`]
        HT_AN_NAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(ys:byte list) = LENGTH(xs:byte list)`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(ys:byte list) = LENGTH(xs:byte list)`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_tlu_keep) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  UNDISCH_THEN `LENGTH(ys:byte list) = LENGTH(xs:byte list)` (K ALL_TAC) THEN ht_an_pass);;

let ht_an_step = new_definition
 `ht_an_step = MAYCHANGE [RIP;RCX;RDX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AN_STEP = prove
 (`!s t. ht_an_step s t ==> ht_an_saved s t /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_an_step;ht_an_saved] THEN HT_READ_FRAME_TAC);;

let HT_AN_FIRST = prove
 (`!pc p q. ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+51) /\
          read RSI s = q /\ read RDX s = p /\ read RCX s = word 2)
     (\s. read RIP s = word(pc+11) /\ read RSI s = word_add q (word 16) /\
          read RDX s = word_add p (word 48) /\ read RCX s = word 1) ht_an_step`,
  REWRITE_TAC[ht_an_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_APINS_EXEC (1--4));;

let HT_AN_LAST = prove
 (`!pc p q. ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+51) /\
          read RSI s = q /\ read RDX s = p /\ read RCX s = word 1)
     (\s. read RIP s = word(pc+64) /\ read RSI s = word_add q (word 16) /\
          read RDX s = word_add p (word 48)) ht_an_step`,
  REWRITE_TAC[ht_an_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_APINS_EXEC (1--4));;

let ht_an_open = new_definition
 `ht_an_open = MAYCHANGE [RIP;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AN_OPEN = prove
 (`!s t. ht_an_open s t ==> ht_an_saved s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_an_open;ht_an_saved] THEN HT_READ_FRAME_TAC);;

let HT_AN_BEGIN = prove
 (`!pc n. n < 2 EXP 64 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word pc /\ read RCX s = word n)
     (\s. read RIP s = word(pc+48) \/ read RIP s = word(pc+11) /\ read RCX s = word 2 /\ 2 <= n)
     ht_an_open`,
  REWRITE_TAC[ht_an_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (word n:int64) = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_APINS_EXEC [1] THEN
  ASM_CASES_TAC `n < 2` THEN FIRST_X_ASSUM (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_APINS_EXEC [2] THENL [ALL_TAC;X86_STEPS_TAC HT_APINS_EXEC [3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_AN_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+48) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_APINS_EXEC [1;2]);;

let HT_AN_ACCEPT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+64) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_APINS_EXEC [1;2]);;

let ht_an_mem_tac =
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_an_field;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_an_field;ht_input;READ_COMPONENT_COMPOSE];;

let ht_an_two_spec =
 `!pc p q a b c d xs ys us vs.
    LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 /\ LENGTH us < 2 EXP 64 /\ LENGTH vs < 2 EXP 64
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word(pc+11) /\
          read RSI s = q /\ read RDX s = p /\ read RCX s = word 2 /\
          ht_an_field q a xs s /\ ht_an_field (word_add q (word 16)) b ys s /\
          ht_an_field p c us s /\ ht_an_field (word_add p (word 48)) d vs s)
     (\s. read RIP s = word(pc+48) \/ read RIP s = word(pc+64) /\ xs = us /\ ys = vs)
     (\s t. ht_an_saved s t /\ read RSP t = read RSP s)`;;

let HT_AN_TWO = prove
 (ht_an_two_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let row p q a b xs ys t =
    MP_TAC(SPECL [`pc:num`;p;q;a;b;xs;ys] HT_AN_ROW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ht_an_mem_tac;ALL_TAC] THEN
    X_GEN_TAC t THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_an_keep) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_an_pass;ALL_TAC]
  and next p q th t =
    HT_CHAIN_TAC(SPECL [`pc:num`;p;q] th) THENL [ht_an_mem_tac;ALL_TAC] THEN
    X_GEN_TAC t THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (CONJUNCTS_THEN2 ht_an_keep ASSUME_TAC o MATCH_MP HT_AN_STEP)) in
  row `p:int64` `q:int64` `a:int64` `c:int64` `xs:byte list` `us:byte list` `s1:x86state` THEN
  next `p:int64` `q:int64` HT_AN_FIRST `s2:x86state` THEN
  row `word_add p (word 48):int64` `word_add q (word 16):int64` `b:int64` `d:int64`
      `ys:byte list` `vs:byte list` `s3:x86state` THEN
  next `word_add p (word 48):int64` `word_add q (word 16):int64` HT_AN_LAST `s4:x86state` THEN
  ht_an_pass);;

let HT_AN_FIELDS = prove
 (`!rows p s. 2 <= LENGTH rows /\ ht_mf_rows p rows s ==>
    ?c d us vs more. MAP SND rows = CONS us (CONS vs more) /\
        LENGTH us < 2 EXP 64 /\ LENGTH vs < 2 EXP 64 /\
        ht_an_field p c us s /\ ht_an_field (word_add p (word 48)) d vs s`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `rows:(int64#byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH;ARITH_RULE `~(2 <= 0)`] THEN
  STRUCT_CASES_TAC (ISPEC `t:(int64#byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH;ARITH_RULE `~(2 <= SUC 0)`;ht_mf_rows;ht_an_field;MAP;CONS_11] THEN MESON_TAC[]);;

let ht_an_exit th =
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] th) THENL [ht_an_mem_tac;ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_tlu_keep o MATCH_MP HT_TLU_RET_KEEP)) THEN ht_an_pass;;

let ht_apins_spec =
 `!pc stack ra rows p q a b xs ys.
    LENGTH rows < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = q /\ read RDX s = p /\ read RCX s = word(LENGTH rows) /\
          ht_an_field q a xs s /\ ht_an_field (word_add q (word 16)) b ys s /\ ht_mf_rows p rows s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?more. MAP SND rows = CONS xs (CONS ys more)))
     ht_an_saved`;;

let HT_APINS_MACHINE = prove
 (ht_apins_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`LENGTH(rows:(int64#byte list)list)`] HT_AN_BEGIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_an_saved] o MATCH_MP HT_AN_OPEN)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_an_exit HT_AN_REJECT;ALL_TAC] THEN
  MP_TAC(SPECL [`rows:(int64#byte list)list`;`p:int64`;`s:x86state`] HT_AN_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`q:int64`;`a:int64`;`b:int64`;`c:int64`;`d:int64`;
    `xs:byte list`;`ys:byte list`;`us:byte list`;`vs:byte list`] HT_AN_TWO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ht_an_mem_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 ht_an_keep ASSUME_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ht_an_exit HT_AN_REJECT;ht_an_exit HT_AN_ACCEPT THEN MESON_TAC[]]);;

let HT_AN_DESCRIPTOR = prove
 (`!n a r vs ptr zs buf s.
    ht_ds_rows ptr zs (CONS n (CONS a (CONS r vs))) buf s /\ LENGTH zs < 2 EXP 64 ==>
    ?b c xs ys. LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 /\
       ht_an_field (word_add buf (word 16)) b xs s /\
       ht_an_field (word_add (word_add buf (word 16)) (word 16)) c ys s /\
       ht_symbol (MAP val xs) = SOME a /\ ht_symbol (MAP val ys) = SOME r`,
  REWRITE_TAC[ht_ds_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`word_add ptr (word(SUC(LENGTH(bs:byte list)))):int64`;
    `word_add (word_add ptr (word(SUC(LENGTH(bs:byte list))))) (word(SUC(LENGTH(bs':byte list)))):int64`;
    `bs':byte list`;`bs'':byte list`] THEN
  ASM_REWRITE_TAC[ht_an_field] THEN
  UNDISCH_TAC `LENGTH(zs:byte list) < 2 EXP 64` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let HT_APINS_DESCRIPTOR = prove
 (`!pc stack ra rows p buf ptr zs n a r vs.
    LENGTH rows < 2 EXP 64 /\ LENGTH zs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apins_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = word_add buf (word 16) /\ read RDX s = p /\ read RCX s = word(LENGTH rows) /\
          ht_ds_rows ptr zs (CONS n (CONS a (CONS r vs))) buf s /\ ht_mf_rows p rows s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?xs ys more. MAP SND rows = CONS xs (CONS ys more) /\
                ht_symbol (MAP val xs) = SOME a /\ ht_symbol (MAP val ys) = SOME r))
     ht_an_saved`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:string`;`a:string`;`r:string`;`vs:string list`;`ptr:int64`;`zs:byte list`;
                `buf:int64`;`s:x86state`] HT_AN_DESCRIPTOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`rows:(int64#byte list)list`;`p:int64`;
          `word_add buf (word 16):int64`;`b:int64`;`c:int64`;`xs:byte list`;`ys:byte list`] HT_APINS_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`xs:byte list`;`ys:byte list`;`more:(byte list)list`] THEN
  ASM_REWRITE_TAC[]);;
