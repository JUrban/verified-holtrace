(* Resolve all three numeric operands, then use the decoded absolute
   slots to check the witness in the pre-extension theorem store. *)
needs "../outer-proof/trio.ml";;
needs "../outer-proof/witness.ml";;

let ht_ahead_mc = define_assert_from_elf "ht_ahead_mc" "../ahead.o"
 ([0x48;0x8b;0x93;0x90;0x00;0x00;0x00;0x48;0x8b;0x4b;0x68;0x4c;
   0x8b;0x83;0x80;0x00;0x00;0x00;0x4c;0x8b;0x8b;0xb0;0x00;0x00;
   0x00;0xe8;0x83;0x00;0x00;0x00;0x48;0x83;0xfa;0xff;0x74;0x7a;
   0x49;0x89;0xd7;0x4d;0x89;0xc6;0x48;0x89;0xc5;0x48;0x89;0xce;
   0x48;0x89;0xc2;0x48;0x89;0xdf]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_witness_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_trio_mc))));;

let HT_AHEAD_EXEC = X86_MK_EXEC_RULE ht_ahead_mc;;
let HT_AHEAD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ahead_mc ht_witness_mc 54;;

let ht_ah_frame = new_definition
 `ht_ah_frame stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32));
               memory :> bytes64 (word_sub stack (word 40));
               memory :> bytes64 (word_sub stack (word 48));
               memory :> bytes64 (word_sub stack (word 56));
               memory :> bytes64 (word_sub stack (word 64));
               memory :> bytes64 (word_sub stack (word 72))]`;;

let ht_ah_area = new_definition
 `ht_ah_area (stack:int64) = (word_sub stack (word 72),72)`;;

let HT_AH_KEEP = prove
 (`!stack s t. ht_ah_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected [ht_ah_area stack] s t`,
  REWRITE_TAC[ht_ah_frame;ht_claim_regs;ht_ah_area] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let ht_ah_decode_spec =
 `!pc stack ctx a bs tbl nt nm nq.
    LENGTH bs < 2 EXP 64 - 1 /\ nt < 2 EXP 64 /\ nm < 2 EXP 64 /\ nq < 2 EXP 64 /\
    ALL (nonoverlapping (ht_ah_area stack)) [(word pc,555);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ahead_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word nq /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc+30) /\ read RSP s = stack /\
          ht_trio_result (ht_decode_trio nt nm nq (MAP val bs)) s)
     (ht_ah_frame stack)`;;

let HT_AH_DECODE = prove
 (ht_ah_decode_spec,
  REWRITE_TAC[ALL;ht_ah_frame;ht_ah_area;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_AHEAD_EXEC (1--5) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_ahead_mc,HT_AHEAD_EXEC,161,ht_trio_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_TRIO_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`nt:num`;`nm:num`;`nq:num`;
    `pc + 161`;`word_sub stack (word 8):int64`;`word(pc+30):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ah_route_frame = new_definition
 `ht_ah_route_frame = MAYCHANGE [RIP;RSP;RAX;RDX;RDI;RSI;R14;R15;RBP] ,,
                      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AH_ROUTE_KEEP = prove
 (`!s t. ht_ah_route_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_ah_route_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_AH_SAVED = prove
 (`!s t. ht_witness_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s /\
    read RSI t = read RSI s /\ read RBP t = read RBP s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s`,
  REWRITE_TAC[ht_witness_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_ah_failed = new_definition
 `ht_ah_failed stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0`;;

let ht_ah_next = new_definition
 `ht_ah_next pc stack ctx decoded s <=>
    ?u j i rest. decoded = SOME(u,j,i,rest:num list) /\
      read RIP s = word(pc+54) /\ read RSP s = stack /\ read RDI s = ctx /\
      read RSI s = word i /\ read RDX s = word j /\ read RBP s = word j /\
      read R14 s = word u /\ read R15 s = word(LENGTH rest)`;;

let ht_ah_route_spec =
 `!pc stack ctx ra decoded.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ahead_mc /\ read RIP s = word(pc+30) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ ht_trio_result decoded s)
     (\s. ht_ah_failed stack ra s \/ ht_ah_next pc stack ctx decoded s)
     ht_ah_route_frame`;;

let HT_AH_ROUTE = prove
 (ht_ah_route_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ah_route_frame;ht_ah_failed;ht_ah_next;SOME_FLAGS] THEN
  SPEC_TAC (`decoded:(num#num#num#num list)option`,`decoded:(num#num#num#num list)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_trio_result;option_INJ;PAIR_EQ;option_DISTINCT] THEN
  let reject = X86_STEPS_TAC HT_AHEAD_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AHEAD_EXEC [1;2] THEN reject;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:num`;`j:num`;`i:num`;`rest:num list`] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AHEAD_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `word(LENGTH(rest:num list)):int64 = word 18446744073709551615` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_AHEAD_EXEC [2] THENL [reject;ALL_TAC] THEN
  X86_STEPS_TAC HT_AHEAD_EXEC (3--8) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`i:num`;`rest:num list`] THEN REWRITE_TAC[]);;

let ht_ah_keep = new_definition
 `ht_ah_keep stack s t <=> ht_claim_regs s t /\ ht_protected [ht_ah_area stack] s t`;;

let HT_AH_AFTER = prove
 (`!stack s t u. ht_ah_keep stack s t /\
    ht_claim_regs t u /\ read memory u = read memory t ==> ht_ah_keep stack s u`,
  REWRITE_TAC[ht_ah_keep;ht_protected;ht_claim_regs;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AH_RETURN = prove
 (`!stack ra s t. read (memory :> bytes64 stack) s = ra /\ ht_ah_keep stack s t ==>
    read (memory :> bytes64 stack) t = ra`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ah_keep] THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`[(stack:int64,8)]`;`[ht_ah_area stack]`;
     `\s. read (memory :> bytes64 stack) s = ra`;`s:x86state`;`t:x86state`] HT_FRAME)) THEN
  ASM_REWRITE_TAC[ALLPAIRS;ALL;HT_WORD_FOOTPRINT] THEN REWRITE_TAC[ht_ah_area] THEN NONOVERLAPPING_TAC);;

let HT_AH_CODE = prove
 (`!pc stack s t. bytes_loaded s (word pc) ht_ahead_mc /\ ht_ah_keep stack s t /\
    nonoverlapping (ht_ah_area stack) (word pc,555) ==> bytes_loaded t (word pc) ht_ahead_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ah_keep] THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`[(word pc:int64,LENGTH ht_ahead_mc)]`;`[ht_ah_area stack]`;
     `\s. bytes_loaded s (word pc) ht_ahead_mc`;`s:x86state`;`t:x86state`] HT_FRAME)) THEN
  ASM_REWRITE_TAC[ALLPAIRS;ALL;HT_BYTES_FOOTPRINT] THEN REWRITE_TAC[fst HT_AHEAD_EXEC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_ah_area]) THEN REWRITE_TAC[ht_ah_area] THEN NONOVERLAPPING_TAC);;

let ht_ah_resolve_spec =
 `!pc stack ctx a bs tbl nt nm nq ra.
    LENGTH bs < 2 EXP 64 - 1 /\ nt < 2 EXP 64 /\ nm < 2 EXP 64 /\ nq < 2 EXP 64 /\
    ALL (nonoverlapping (ht_ah_area stack)) [(word pc,555);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ahead_mc /\ read RIP s = word pc /\
          read (memory :> bytes64 stack) s = ra /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word nq /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. ht_ah_failed stack ra s \/
          ht_ah_next pc stack ctx (ht_decode_trio nt nm nq (MAP val bs)) s)
     (ht_ah_keep stack)`;;

let HT_AH_RESOLVE = prove
 (ht_ah_resolve_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_AH_DECODE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o REWRITE_RULE[GSYM ht_ah_keep] o MATCH_MP HT_AH_KEEP)) THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;
    `ht_decode_trio nt nm nq (MAP val (bs:byte list))`] HT_AH_ROUTE) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_AH_CODE THEN MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_AH_RETURN THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC (REWRITE_RULE[ht_ah_keep;ht_claim_regs]) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_AH_ROUTE_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AH_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
