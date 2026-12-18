(* The unpinned claim path reopens the C slot in the current graph.
   Compare both the actual name and the body against the decoded claim. *)
needs "../../proof/defhead_equation.ml";;
needs "../outer-proof/opaque_address.ml";;
needs "../outer-proof/opaque_table.ml";;

needs "../outer-proof/auxiliary_bytes.ml";;

let HT_FX_EXEC = X86_MK_EXEC_RULE ht_flex_mc;;

let ht_fx_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_FX_EXEC [n];;

let ht_fx_frame = new_definition
 `ht_fx_frame = MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_FX_SAVE = prove
 (`!s t. ht_fx_frame s t ==>
    ht_dh_post s t /\ read R8 t = read R8 s /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_fx_frame;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_fx_raw_spec =
 `!pc ctx slots stack ra i packed mb nb outer inner k w x y.
    SUC i < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc+145) /\ read RAX s = word(SUC i) /\
          read R8 s = x /\ read R14 s = y /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots i)) s = packed /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = outer /\
          read (memory :> bytes64 (ht_key_addr mb (ht_hi31 outer))) s = inner /\
          read (memory :> bytes64 (ht_key_addr mb (ht_lo31 inner))) s = k /\
          read (memory :> bytes64 (ht_key_addr nb (word_ushr k 31))) s = w)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_lo31 outer = x /\ word_ushr w 8 = y))
     ht_fx_frame`;;

let HT_FX_RAW = prove
 (ht_fx_raw_spec,
  REWRITE_TAC[ht_fx_frame;ht_key_addr;ht_hi31;ht_lo31;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add slots (word(8 * val(word(SUC i):int64) + 18446744073709551608)):int64 =
                ht_cell slots i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ht_cell;
      ARITH_RULE `8*SUC i+18446744073709551608=8*i+18446744073709551616`] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_FX_EXEC (1--10) THEN
  ht_fx_branch `(word_zx (word_and (word_zx (outer:int64):int32) (word 2147483647)):int64) = x` 11 THENL
   [X86_STEPS_TAC HT_FX_EXEC (12--27) THEN
    ht_fx_branch `word_ushr (w:int64) 8 = y` 28 THEN X86_STEPS_TAC HT_FX_EXEC [29;30];
    X86_STEPS_TAC HT_FX_EXEC [12;13]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FX_PROBE = prove
 (`!pc ctx ptr stack ra j u.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc+129) /\ read R14 s = j /\
          read (memory :> bytes64 (word_add ctx (word 368))) s = ptr /\
          read (memory :> bytes64 (ht_cell ptr (val j))) s = u)
     (\s. if u = word 0 then read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
                               read RAX s = word 0
          else read RIP s = word(pc+145) /\ read RSP s = stack /\ read RAX s = u)
     ht_fx_frame`,
  REWRITE_TAC[ht_fx_frame;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FX_EXEC (1--3) THEN ht_fx_branch `u:int64 = word 0` 4 THENL
   [X86_STEPS_TAC HT_FX_EXEC [5;6];ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FX_KEYS = prove
 (`!ctx names types nodes s packed name rhs.
    ht_od_graph ctx names types nodes s /\
    nodes (val(word_ushr packed 32)) (Var (ht_user name) (typeof rhs) === rhs) /\ ~(name = "")
    ==> names (val(ht_od_suffix ctx (ht_od_left ctx packed s) s)) name /\
        nodes (val(ht_lo31 (ht_ex_read ctx 64 (word_ushr packed 32) s))) rhs`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> ACCEPT_TAC(CONJ
    (CONJUNCT1(MATCH_MP HT_OD_EQUATION h))
    (CONJUNCT2(MATCH_MP HT_OD_COMB (REWRITE_RULE[equation]
      (CONJ (CONJUNCT1 h) (CONJUNCT1(CONJUNCT2 h)))))))));;

let HT_FX_EQUAL = prove
 (`!names nodes i j name other rhs body.
    ht_codes (names:num->string->bool) /\ ht_codes (nodes:num->term->bool) /\
    names i name /\ names i other /\ nodes j rhs /\ nodes j body
    ==> name = other /\ rhs = body`,
  REWRITE_TAC[ht_codes] THEN MESON_TAC[]);;
