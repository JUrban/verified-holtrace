(* The candidate interval must consist of distinct Boolean hypotheses. *)
needs "../outer-proof/weave_set.ml";;

let ht_unique_mc = define_assert_from_elf "ht_unique_mc" "../unique.o"
 ([0x49;0x39;0xf1;0x74;0x46;0x48;0x8b;0x06;0x49;0x8b;0x04;0xc2;
   0x89;0xc1;0x48;0xff;0xc9;0x48;0xc1;0xe1;0x04;0x4c;0x8b;0x47;
   0x20;0x49;0x83;0x3c;0x08;0x00;0x75;0x28;0x48;0xc1;0xe8;0x20;
   0x41;0x8b;0x04;0x83;0x48;0x83;0xc6;0x08;0x48;0x89;0xf1;0x49;
   0x39;0xc9;0x74;0xcc;0x4c;0x8b;0x01;0x47;0x8b;0x44;0xc2;0x04;
   0x43;0x3b;0x04;0x83;0x74;0x06;0x48;0x83;0xc1;0x08;0xeb;0xe7;
   0x31;0xc0;0xc3]);;

let HT_UNIQUE_EXEC = X86_MK_EXEC_RULE ht_unique_mc;;

let ht_unique_frame = new_definition
 `ht_unique_frame = MAYCHANGE [RIP;RAX;RSI;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_unique_step_spec =
 `!pc ctx slots cache tb p e i w k a.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_unique_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read RSI s = p /\ read R9 s = e /\ read R10 s = slots /\
          read R11 s = cache /\ read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 p) s = i /\
          read (memory :> bytes64 (word_add slots (word(8*val i)))) s = w /\
          read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx w:int32)))) s = k /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_ushr w 32))))) s = a)
     (\s. if p = e then read RIP s = word(pc+75)
          else if k = word 0 then read RIP s = word(pc+47) /\
            read RSI s = word_add p (word 8) /\ read RCX s = word_add p (word 8) /\
            read RAX s = word_zx a
          else read RIP s = word(pc+72))
     ht_unique_frame`;;

let ht_unique_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_UNIQUE_EXEC [n];;


let HT_UNIQUE_STEP = prove
 (ht_unique_step_spec,
  REWRITE_TAC[ht_unique_frame;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_UNIQUE_EXEC [1] THEN
  ht_unique_branch `e:int64 = p` 2 THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_UNIQUE_EXEC (3--9) THEN
  ht_unique_branch `k:int64 = word 0` 10 THENL
   [X86_STEPS_TAC HT_UNIQUE_EXEC (11--14);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_unique_scan_spec =
 `!pc slots cache p e i n a b u.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_unique_mc /\ read RIP s = word(pc+47) /\
          read RSI s = u /\ read RCX s = p /\ read R9 s = e /\ read R10 s = slots /\
          read R11 s = cache /\ read RAX s = word_zx (a:int32) /\
          read (memory :> bytes64 p) s = i /\
          read (memory :> bytes32 (word_add slots (word(8*val i+4)))) s = n /\
          read (memory :> bytes32 (word_add cache (word(4*val (word_zx n:int64))))) s = b)
     (\s. read RSI s = u /\
          (if p = e then read RIP s = word pc
           else if a = b then read RIP s = word(pc+72)
           else read RIP s = word(pc+47) /\ read RCX s = word_add p (word 8) /\
                read RAX s = word_zx a))
     ht_unique_frame`;;

let HT_UNIQUE_SCAN = prove
 (ht_unique_scan_spec,
  REWRITE_TAC[ht_unique_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_UNIQUE_EXEC [1] THEN
  ht_unique_branch `e:int64 = p` 2 THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_UNIQUE_EXEC (3--5) THEN
  ht_unique_branch `a:int32 = b` 6 THENL
   [ALL_TAC;X86_STEPS_TAC HT_UNIQUE_EXEC [7;8]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_UNIQUE_KEEP = prove
 (`!s t. ht_unique_frame s t ==> read memory t = read memory s /\
    read R9 t = read R9 s /\ read R10 t = read R10 s /\ read R11 t = read R11 s /\
    read RSP t = read RSP s /\ read RBX t = read RBX s /\ read RDI t = read RDI s /\
    read RDX t = read RDX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s`,
  REWRITE_TAC[ht_unique_frame] THEN HT_READ_FRAME_TAC);;

let HT_UNIQUE_JOIN = prove
 (`!s t u. ht_unique_frame s t /\ ht_unique_frame t u ==> ht_unique_frame s u`,
  SUBGOAL_THEN `ht_unique_frame ,, ht_unique_frame = ht_unique_frame` MP_TAC THENL
   [REWRITE_TAC[ht_unique_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[seq;FUN_EQ_THM] THEN MESON_TAC[]]);;

let ht_weave_key = new_definition
 `ht_weave_key slots cache p m =
   read (bytes32 (word_add cache (word (4 * val
     (read (bytes32 (word_add slots (word(8 * val(read (bytes64 p) m)+4)))) m))))) m`;;

let HT_WEAVE_KEY = prove
 (`!slots cache p m. ht_weave_word slots cache p m = word_zx (ht_weave_key slots cache p m)`,
  REWRITE_TAC[HT_WEAVE_WORD;ht_weave_key]);;

let ht_unique_search_spec =
 `!xs pc slots cache m p e a u.
    ht_weave_list slots cache m xs p e ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_unique_mc /\ read RIP s = word(pc+47) /\
          read RSI s = u /\ read RCX s = p /\ read R9 s = e /\ read R10 s = slots /\
          read R11 s = cache /\ read RAX s = word_zx (a:int32) /\ read memory s = m)
     (\s. read RSI s = u /\
          (read RIP s = word(pc+72) \/ read RIP s = word pc /\ ~MEM (word_zx a) xs))
     ht_unique_frame`;;

let HT_UNIQUE_SEARCH = prove
 (ht_unique_search_spec,
  let run =
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_weave_list;HT_WEAVE_KEY;ensures;MEM] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    let args = ht_weave_operands `p:int64` in
    HT_CHAIN_TAC(SPECL [`pc:num`;`slots:int64`;`cache:int64`;`p:int64`;`e:int64`;
       hd args;el 1 args;`a:int32`;`ht_weave_key slots cache p m`;`u:int64`] HT_UNIQUE_SCAN) THENL
     [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;HT_WEAVE_ZX;ht_weave_key];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[] in
  LIST_INDUCT_TAC THENL
   [run THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_UNIQUE_KEEP) THEN
  REMOVE_THEN "ih" (fun ih -> FIRST_ASSUM(fun h ->
    HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`slots:int64`;`cache:int64`;`m:int64->byte`;
      `word_add p (word 8):int64`;`e:int64`;`a:int32`;`u:int64`] ih) h))) THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_unique_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC HT_UNIQUE_JOIN THEN
     EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN UNDISCH_TAC `word_zx (ht_weave_key slots cache p m):int64 = h` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM VAL_EQ;HT_WEAVE_ZX] THEN
  ASM_REWRITE_TAC[VAL_EQ]);;
