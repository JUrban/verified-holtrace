(* TRANS compares the middle terms and the two endpoints modulo alpha. *)
needs "../outer-proof/equations.ml";;

let ht_trans_mc = define_assert_from_elf "ht_trans_mc" "../trans.o"
 ([0x42;0x8b;0x04;0x9e;0x42;0x3b;0x04;0x86;0x75;0x13;0x8b;0x04;
   0xae;0x42;0x3b;0x04;0xb6;0x75;0x0a;0x42;0x8b;0x04;0x8e;0x42;
   0x3b;0x04;0xbe;0x74;0x03;0x31;0xc0;0xc3]);;

let HT_TRANS_EXEC = X86_MK_EXEC_RULE ht_trans_mc;;

let ht_trans_spec =
 `!pc stack ra cache a b c d l r i j k u v w.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_trans_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = cache /\
          read RBP s = a /\ read R11 s = b /\ read R8 s = c /\ read R9 s = d /\
          read R14 s = l /\ read R15 s = r /\
          read (memory :> bytes32 (word_add cache (word(4 * val a)))) s = i /\
          read (memory :> bytes32 (word_add cache (word(4 * val b)))) s = j /\
          read (memory :> bytes32 (word_add cache (word(4 * val c)))) s = k /\
          read (memory :> bytes32 (word_add cache (word(4 * val d)))) s = u /\
          read (memory :> bytes32 (word_add cache (word(4 * val l)))) s = v /\
          read (memory :> bytes32 (word_add cache (word(4 * val r)))) s = w)
     (\s. if j = k /\ i = v /\ u = w then read RIP s = word(pc+32) /\ read RSP s = stack
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_merge_return`;;

let HT_TRANS = prove
 (ht_trans_spec,
  REWRITE_TAC[ht_merge_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  let test cond n =
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MERGE_ZX]) THEN
    ASM_CASES_TAC cond THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_TRANS_EXEC [n] THENL
     [ALL_TAC;X86_STEPS_TAC HT_TRANS_EXEC [n+1;n+2] THEN ENSURES_FINAL_STATE_TAC THEN
       ASM_REWRITE_TAC[]] in
  X86_STEPS_TAC HT_TRANS_EXEC [1;2] THEN test `j:int32 = k` 3 THEN
  X86_STEPS_TAC HT_TRANS_EXEC [4;5] THEN test `i:int32 = v` 6 THEN
  X86_STEPS_TAC HT_TRANS_EXEC [7;8] THEN test `u:int32 = w` 9 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TRANS_FRAME = prove
 (`!s t. ht_merge_return s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RDI t = read RDI s`,
  REWRITE_TAC[ht_merge_return;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_trans_result_spec =
 `!left right p a b c d l r.
    ht_wt left /\ ht_wt p /\ typeof p = Bool /\
    left = (a === b) /\ right = (c === d) /\ p = (l === r) /\
    ht_localize b [] = ht_localize c [] /\
    ht_localize a [] = ht_localize l [] /\
    ht_localize d [] = ht_localize r []
    ==> ht_concludes 86 left right p`;;

let HT_TRANS_RESULT = prove
 (ht_trans_result_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_concludes;ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC [`a:term`;`b:term`;`c:term`;`d:term`] THEN
  SUBGOAL_THEN `typeof l = typeof a` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[HT_WT;HT_LOCAL_ACONV]) THEN
    UNDISCH_TAC `welltyped p` THEN UNDISCH_TAC `welltyped left` THEN
    ASM_REWRITE_TAC[equation;WELLTYPED_CLAUSES] THEN ASM_MESON_TAC[ACONV_TYPE];
    ASM_REWRITE_TAC[HT_IMAGE_EQ]]);;

let ht_sides_regs =
  [`read RBP s`;`read R11 s`;`read R8 s`;`read R9 s`;`read R14 s`;`read R15 s`];;

let ht_side_key v = subst[v,`v:int64`]
  `read (bytes32 (word_add cache (word (4*val (v:int64))))) (m:int64->byte)`;;

let ht_trans_check_spec = `ht_sides_check ht_trans_mc 86`;;

let HT_TRANS_CHECK = prove
 (ht_trans_check_spec,
  REWRITE_TAC[ht_sides_check;ht_sides;ensures;fst HT_TRANS_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL ([`pc:num`;`stack:int64`;`ra:int64`;`cache:int64`] @ ht_sides_regs @
    map ht_side_key ht_sides_regs) HT_TRANS) THENL
   [UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TRANS_FRAME)) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_claim_regs] THEN DISJ2_TAC THEN
  MATCH_MP_TAC HT_TRANS_RESULT THEN MAP_EVERY EXISTS_TAC
    [`a:term`;`b:term`;`c:term`;`d:term`;`l:term`;`r:term`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[HT_ENCODED_EQ]);;

(* V guard followed by three equation reads and the archive walk. *)


let ht_guardtrans_mc = define_assert_from_elf "ht_guardtrans_mc" "../guardtrans.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x56;0x0f;0x85;0x70;0x03;
   0x00;0x00]);;

let HT_GUARDTRANS_EXEC = X86_MK_EXEC_RULE ht_guardtrans_mc;;

let HT_TRANS_GUARD = prove
 (`ht_guard ht_guardtrans_mc 86 880`,ht_guard_tac HT_GUARDTRANS_EXEC 86);;

let ht_trans_rule_mc = new_definition
 `ht_trans_rule_mc = APPEND ht_guardtrans_mc
     (APPEND (APPEND ht_triple_mc (APPEND ht_equations_mc ht_trans_mc)) ht_sets_mc)`;;

let HT_TRANS_VALIDATOR = prove
 (`ht_cached_validator ht_trans_rule_mc 86`,
  REWRITE_TAC[ht_trans_rule_mc] THEN MATCH_MP_TAC HT_GUARD_BINARY THEN
  EXISTS_TAC `880` THEN REWRITE_TAC[HT_TRANS_GUARD;ht_binary_tag] THEN
  MATCH_MP_TAC HT_EQUATIONS_CHECK THEN ACCEPT_TAC HT_TRANS_CHECK);;

let HT_TRANS_SKIP = prove
 (`!t. ~(word t:int64 = word 86) ==> ht_skip_validator ht_trans_rule_mc t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_trans_rule_mc] THEN MATCH_MP_TAC HT_GUARD_SKIP THEN
  MAP_EVERY EXISTS_TAC [`86`;`880`] THEN ASM_REWRITE_TAC[HT_TRANS_GUARD;LENGTH_APPEND;
    fst HT_TRIPLE_EXEC;HT_EQUATIONS_LENGTH;HT_SETS_LENGTH;fst HT_TRANS_EXEC]
  THEN CONV_TAC NUM_REDUCE_CONV);;
