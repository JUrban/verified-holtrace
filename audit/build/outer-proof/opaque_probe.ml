(* Read a one-based slot from the symbol table. Zero means absent.
   An index into the wrong declaration fails the suffix comparison. *)
needs "../outer-proof/opaque_table.ml";;

let ht_od_ro = new_definition
 `ht_od_ro = MAYCHANGE [RIP;RAX;RDX;RDI;R14;R15] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_od_saved = new_definition
 `ht_od_saved s t <=>
    read RSP t = read RSP s /\ ht_claim_regs s t /\ read memory t = read memory s`;;

let HT_OD_READ = prove
 (`!s t. ht_od_ro s t ==> ht_od_saved s t`,
  REWRITE_TAC[ht_od_ro;ht_od_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_OD_PROBE = prove
 (`!pc ctx ptr i b u.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+243) /\ read RBX s = ctx /\ read RAX s = i /\ read RSI s = b /\
          read (memory :> bytes64 (word_add ctx (word 368))) s = ptr /\
          read (memory :> bytes64 (ht_cell ptr (val i))) s = u)
     (\s. if u = word 0 then read RIP s = word(pc+737)
          else read RIP s = word(pc+269) /\ read R14 s = i /\ read R15 s = b /\ read RAX s = u)
     ht_od_ro`,
  REWRITE_TAC[ht_od_ro;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC (1--5) THEN ht_og_branch `u:int64 = word 0` 6 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OD_TEST = prove
 (`!pc ctx tb i j a b.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+283) /\ read RBX s = ctx /\
          read R14 s = i /\ read R15 s = b /\ read RAX s = j /\ read RSI s = a /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb)
     (\s. if j = i then read RIP s = word(pc+2197) /\
               read RDI s = tb /\ read RSI s = a /\ read RDX s = b
          else read RIP s = word(pc+737))
     ht_od_ro`,
  REWRITE_TAC[ht_od_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_og_branch `j:int64 = i` 2 THENL
   [X86_STEPS_TAC HT_OG_EXEC (3--5);ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OD_BAD = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+737) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_od_call_frame = new_definition
 `ht_od_call_frame stack =
    MAYCHANGE [RIP;RSP;RAX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_od_lookup_spec =
 `!pc ctx slots stack i x.
    SUC i < 2 EXP 64 /\ nonoverlapping (word pc,3578) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+269) /\ read RBX s = ctx /\ read RAX s = word(SUC i) /\
          read RSP s = stack /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots i)) s = x)
     (\s. read RIP s = word(pc+304) /\ read RAX s = x /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+283))
     (ht_od_call_frame stack)`;;

let HT_OD_LOOKUP = prove
 (ht_od_lookup_spec,
  REWRITE_TAC[ht_od_call_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add slots (word(8 * val(word(SUC i):int64) + 18446744073709551608)):int64 =
                ht_cell slots i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ht_cell;
      ARITH_RULE `8*SUC i+18446744073709551608=8*i+18446744073709551616`] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2;3] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_od_begin_spec =
 `!pc ctx slots stack i x.
    SUC i < 2 EXP 64 /\ nonoverlapping (word pc,3578) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+218) /\ read RBX s = ctx /\ read RSP s = stack /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(SUC i) /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots i)) s = x)
     (\s. read RIP s = word(pc+348) /\ read RAX s = word_ushr x 32 /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+243))
     (ht_od_call_frame stack)`;;

let HT_OD_BEGIN = prove
 (ht_od_begin_spec,
  REWRITE_TAC[ht_od_call_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add slots (word(8 * val(word(SUC i):int64) + 18446744073709551608)):int64 =
                ht_cell slots i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ht_cell;
      ARITH_RULE `8*SUC i+18446744073709551608=8*i+18446744073709551616`] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2;3;4;5] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OD_CALL = prove
 (`!stack s t. ht_od_call_frame stack s t ==>
    ht_visit_post stack s t /\ read R14 t = read R14 s /\ read R15 t = read R15 s`,
  REWRITE_TAC[ht_od_call_frame;ht_visit_post;ht_claim_regs;ht_visit_area] THEN HT_PROTECT_TAC);;

let HT_OD_POST = prove
 (`!stack s t. ht_od_frame s t ==> ht_visit_post stack s t /\
    read R14 t = read R14 s /\ read R15 t = read R15 s`,
  MESON_TAC[HT_VISIT_BEFORE;HT_OD_SAVE]);;

let HT_OD_STABLE = prove
 (`!stack s t. ht_od_ro s t ==> ht_visit_post stack s t /\ read RSP t = read RSP s`,
  MESON_TAC[HT_VISIT_BEFORE;HT_OD_READ;ht_od_saved]);;
