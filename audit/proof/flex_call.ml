(* The descriptor word count selects either the original comparison
   at offset 740 in the preceding gate or an unpinned equation check. *)
needs "../../proof/flex_lookup.ml";;

let ht_fx_choose = new_definition
 `ht_fx_choose = MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_FX_CHOOSE_KEEP = prove
 (`!s t. ht_fx_choose s t ==> ht_dh_post s t /\ read RSP t = read RSP s /\
    read RAX t = read RAX s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_fx_choose;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_fx_choose_spec =
 `!intro pc ptr n. ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\
          read RIP s = word(pc + (if intro then 0 else 2)) /\ read RSI s = ptr /\
          read (memory :> bytes64 (word_add ptr (word 8))) s = n)
     (\s. read RIP s = (if n = word 0 then word(pc + (if intro then 68 else 13))
                         else word_sub (word pc) (word 1757)))
     ht_fx_choose`;;

let HT_FX_CHOOSE = prove
 (ht_fx_choose_spec,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN
  REWRITE_TAC[ht_fx_choose;SOME_FLAGS;ADD_CLAUSES] THEN ENSURES_INIT_TAC "s0" THENL
   [X86_STEPS_TAC HT_FX_EXEC [1;2] THEN ht_fx_branch `n:int64 = word 0` 3;
    X86_STEPS_TAC HT_FX_EXEC [1] THEN ht_fx_branch `n:int64 = word 0` 2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_BLAST);;

let ht_fx_call = new_definition
 `ht_fx_call stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_FX_CALL_KEEP = prove
 (`!stack s t. ht_fx_call stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_fx_call;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_fx_call_spec =
 `!intro pc ctx stack pin slots i packed nb mb p n.
    nonoverlapping (word pc,255) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\ read RBX s = ctx /\ read RSP s = stack /\
          read RIP s = word(pc + (if intro then 68 else 13)) /\ read RAX s = i /\
          read RSI s = word_add pin (word(if intro then 16 else 32)) /\
          read (memory :> bytes64 pin) s = p /\
          read (memory :> bytes64 (word_add pin (word 8))) s = n /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = packed /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 ctx) s = nb)
     (\s. read RIP s = word(pc+255) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s =
            word(pc + (if intro then 105 else 50)) /\
          read R11 s = word(if intro then 118 else 99) /\ read RAX s = packed /\
          read RDI s = nb /\ read RDX s = mb /\ read RSI s = p /\ read RCX s = n)
     (ht_fx_call stack)`;;

let HT_FX_CALL = prove
 (ht_fx_call_spec,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN
  REWRITE_TAC[ht_fx_call;ht_cell;SOME_FLAGS] THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FX_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub (word_add a b) b:int64 = a`]) THEN
  X86_STEPS_TAC HT_FX_EXEC (3--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_fx_resume = new_definition
 `ht_fx_resume = MAYCHANGE [RIP;RSP;RAX;RDX;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_FX_RESUME_KEEP = prove
 (`!s t. ht_fx_resume s t ==> ht_dh_post s t /\ read R8 t = read R8 s /\
    read R14 t = read R14 s /\ read RCX t = read RCX s`,
  REWRITE_TAC[ht_fx_resume;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_FX_RESUME = prove
 (`!intro pc ctx stack ra nb tb mb v.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\ read RBX s = ctx /\ read RSP s = stack /\
          read RIP s = word(pc + (if intro then 105 else 50)) /\ read RAX s = v /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb)
     (\s. if v = word 0 then read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
                               read RAX s = word 0
          else read RSP s = stack /\
               (if intro then read RIP s = word(pc+486) /\ read RDI s = tb /\
                              read RSI s = mb /\ read RDX s = nb
                else read RIP s = word(pc+129)))
     ht_fx_resume`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[ht_fx_resume;SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_FX_EXEC [1] THEN
  ht_fx_branch `v:int64 = word 0` 2 THENL
   [X86_STEPS_TAC HT_FX_EXEC [3;4];X86_STEPS_TAC HT_FX_EXEC (3--6);
    X86_STEPS_TAC HT_FX_EXEC [3;4];X86_STEPS_TAC HT_FX_EXEC [3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
