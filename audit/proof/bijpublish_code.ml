(* Save the decoded slot across the selector, then tail-call the
   same publisher as the constant-definition path. *)
needs "../../proof/bijselect.ml";;
needs "../outer-proof/opaque_publish.ml";;

let ht_bijpublish_mc = define_assert_from_elf "ht_bijpublish_mc" "../bijpublish.o"
 ([0x50;0xe8;0x5d;0x00;0x00;0x00;0x41;0x5e;0x48;0x85;0xc0;0x75;
   0x01;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fact_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijselect_mc))));;

let ht_bp_code =
  let bs = fst(chop_list 14 (dest_list(rhs(concl ht_bijpublish_mc)))) in
  new_definition (mk_eq(`ht_bp_code:byte list`,mk_list(bs,`:byte`)));;

let HT_BP_EXEC = X86_MK_EXEC_RULE ht_bp_code;;
let HT_BP_CODE = REWRITE_RULE[ADD_CLAUSES] (BYTES_LOADED_SUBPROGRAM_RULE ht_bijpublish_mc ht_bp_code 0);;
let HT_BP_TAIL = BYTES_LOADED_SUBPROGRAM_RULE ht_bijpublish_mc ht_fact_mc 14;;
let HT_BP_SELECT = BYTES_LOADED_SUBPROGRAM_RULE ht_bijpublish_mc ht_bijselect_mc 99;;

let ht_bp_push = new_definition
 `ht_bp_push stack = MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))]`;;

let ht_bp_pop = new_definition
 `ht_bp_pop = MAYCHANGE [RIP;RSP;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BP_OPEN = prove
 (`!pc stack i. nonoverlapping (word pc,14) (word_sub stack (word 56),56) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bp_code /\ read RIP s = word pc /\
          read RSP s = stack /\ read RAX s = word i)
     (\s. read RIP s = word(pc+99) /\ read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+6) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word i)
     (ht_bp_push stack)`,
  REWRITE_TAC[ht_bp_push] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X86_SIM_TAC HT_BP_EXEC (1--2) THEN ht_bc_finish);;

let HT_BP_CLOSE = prove
 (`!pc stack ra i ok.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bp_code /\ read RIP s = word(pc+6) /\
          read RSP s = word_sub stack (word 8) /\ read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word i /\
          read RAX s = if ok then word 1 else word 0)
     (\s. if ok then read RIP s = word(pc+14) /\ read RSP s = stack /\ read R14 s = word i
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_bp_pop`,
  REWRITE_TAC[ht_bp_pop;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BP_EXEC (1--3) THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets) THENL [ALL_TAC; X86_STEPS_TAC HT_BP_EXEC [4]] THEN
  ENSURES_FINAL_STATE_TAC THEN ht_bc_finish);;

let HT_BP_PUSH_FRAME = prove
 (`!stack s t. ht_bp_push stack s t ==>
    ht_claim_regs s t /\ read RAX t = read RAX s /\
    ht_protected [(word_sub stack (word 56),56)] s t`,
  REWRITE_TAC[ht_bp_push;ht_claim_regs;TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_BP_POP_FRAME = prove
 (`!s t. ht_bp_pop s t ==> ht_dh_post s t`,
  REWRITE_TAC[ht_bp_pop;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;
