(* Two alpha comparisons. A mismatch returns zero. Match falls through. *)
needs "../outer-proof/triple.ml";;

let ht_twice_mc = define_assert_from_elf "ht_twice_mc" "../twice.o"
 ([0x49;0xc1;0xeb;0x20;0x48;0xc1;0xe9;0x20;0x42;0x8b;0x04;0x9e;
   0x42;0x3b;0x04;0x86;0x75;0x09;0x8b;0x04;0x8e;0x42;0x3b;0x04;
   0x8e;0x74;0x03;0x31;0xc0;0xc3]);;

let HT_TWICE_EXEC = X86_MK_EXEC_RULE ht_twice_mc;;

let ht_twice_frame = new_definition
 `ht_twice_frame =
   MAYCHANGE [RIP;RAX;RSP;R11;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_twice_spec =
 `!pc stack ra cache x y i j a b c d.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_twice_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = cache /\ read R11 s = x /\ read RCX s = y /\ read R8 s = i /\ read R9 s = j /\
          read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr x 32))))) s = a /\
          read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr y 32))))) s = b /\
          read (memory :> bytes32 (word_add cache (word(4 * val i)))) s = c /\
          read (memory :> bytes32 (word_add cache (word(4 * val j)))) s = d)
     (\s. if a = c /\ b = d then read RIP s = word(pc+30) /\ read RSP s = stack
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_twice_frame`;;

let HT_TWICE = prove
 (ht_twice_spec,
  REWRITE_TAC[ht_twice_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  let test cond n =
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MERGE_ZX]) THEN
    ASM_CASES_TAC cond THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_TWICE_EXEC [n] THENL
     [ALL_TAC;X86_STEPS_TAC HT_TWICE_EXEC [n+1;n+2] THEN ENSURES_FINAL_STATE_TAC THEN
       ASM_REWRITE_TAC[]] in
  X86_STEPS_TAC HT_TWICE_EXEC (1--4) THEN test `a:int32 = c` 5 THEN
  X86_STEPS_TAC HT_TWICE_EXEC [6;7] THEN test `b:int32 = d` 8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ENCODED_EQ = prove
 (`!nodes cache m f g i j x y.
    ht_encoded nodes cache m f g /\ nodes i x /\ nodes j y /\
    read (bytes32 (word_add cache (word (4*i)))) m = read (bytes32 (word_add cache (word (4*j)))) m
    ==> ht_localize x [] = ht_localize y []`,
  REWRITE_TAC[ht_encoded;ht_active] THEN MESON_TAC[]);;

let HT_TWICE_FRAME = prove
 (`!s t. ht_twice_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RDI t = read RDI s`,
  REWRITE_TAC[ht_twice_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_EQUATION_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read R11 t = read R11 s /\ read RDI t = read RDI s /\ read RDX t = read RDX s /\
        read RCX t = read RCX s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_twice_alpha_spec =
 `!pc stack ra cache x y i j nodes m f g l r a b.
    ht_encoded nodes cache m f g /\ nodes (val(word_ushr (x:int64) 32)) l /\
    nodes (val(word_ushr (y:int64) 32)) r /\ nodes (val(i:int64)) a /\ nodes (val(j:int64)) b ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_twice_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = cache /\ read R11 s = x /\ read RCX s = y /\ read R8 s = i /\ read R9 s = j /\
          read memory s = m)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc+30) /\ read RSP s = stack /\
          ht_localize l [] = ht_localize a [] /\ ht_localize r [] = ht_localize b [])
     ht_twice_frame`;;

let HT_TWICE_ALPHA = prove
 (ht_twice_alpha_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let key v = subst[v,`v:int64`] `read (bytes32 (word_add cache (word (4*val (v:int64))))) (m:int64->byte)` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`cache:int64`;`x:int64`;`y:int64`;`i:int64`;
    `j:int64`;key `word_ushr (x:int64) 32`;key `word_ushr (y:int64) 32`;key `i:int64`;key `j:int64`]
    HT_TWICE) THENL
   [UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN ASM_MESON_TAC[HT_ENCODED_EQ]);;
