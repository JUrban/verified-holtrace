(* The lookup sees two name rows per subset and none for ind. The
   successful path tail-calls the same matcher as ordinary definitions. *)
needs "../../proof/bijlookup.ml";;
needs "../outer-proof/scheme_proper.ml";;

let ht_bijuse_mc = define_assert_from_elf "ht_bijuse_mc" "../bijuse.o"
 ([0x48;0x8b;0x93;0xe0;0x01;0x00;0x00;0x48;0x8b;0x8b;0xd0;0x01;
   0x00;0x00;0x48;0xff;0xc9;0x48;0x01;0xc9;0xe8;0x3c;0x01;0x00;
   0x00;0x48;0x85;0xc0;0x75;0x01;0xc3;0x48;0x8b;0x7b;0x20;0x48;
   0x89;0xc6;0x4c;0x89;0xc2]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_scheme_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijlookup_mc))));;

let HT_BIJUSE_EXEC = X86_MK_EXEC_RULE ht_bijuse_mc;;

let HT_BU_LOOKUP_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijuse_mc ht_bijlookup_mc 341;;
let HT_BU_SCHEME_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijuse_mc ht_scheme_mc 41;;

let ht_bu_push = new_definition
 `ht_bu_push stack = MAYCHANGE [RIP;RSP;RCX;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_bu_branch = new_definition
 `ht_bu_branch = MAYCHANGE [RIP;RSP;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BU_OPEN = prove
 (`!pc stack ctx q n. nonoverlapping (word_sub stack (word 8),8) (word pc,396) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijuse_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read RBX s = ctx /\ read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(SUC n))
     (\s. bytes_loaded s (word(pc+341)) ht_bijlookup_mc /\ read RIP s = word(pc+341) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+25) /\
          read RDX s = q /\ read RCX s = word(2*n))
     (ht_bu_push stack)`,
  REWRITE_TAC[ht_bu_push;SOME_FLAGS;ADD1] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJUSE_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BU_LOOKUP_BYTES) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_BU_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijuse_mc /\ read RIP s = word(pc+25) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_bu_branch`,
  REWRITE_TAC[ht_bu_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_BIJUSE_EXEC (1--3));;

let HT_BU_GO = prove
 (`!pc stack ctx tb id ty. ~(id = word 0) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bijuse_mc /\ read RIP s = word(pc+25) /\ read RSP s = stack /\
          read RBX s = ctx /\ read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read RAX s = id /\ read R8 s = ty)
     (\s. read RIP s = word(pc+41) /\ read RSP s = stack /\
          read RDI s = tb /\ read RSI s = id /\ read RDX s = ty)
     ht_bu_branch`,
  REWRITE_TAC[ht_bu_branch;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN X86_SIM_TAC HT_BIJUSE_EXEC (1--5));;

let HT_BU_PUSH = prove
 (`!stack s t. ht_bu_push stack s t ==> ht_visit_post stack s t /\
    read R8 t = read R8 s /\ read RDI t = read RDI s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_bu_push;ht_visit_post;ht_visit_area;ht_claim_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_BU_BRANCH = prove
 (`!stack s t. ht_bu_branch s t ==> ht_visit_post stack s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_VISIT_BEFORE THEN
  UNDISCH_TAC `ht_bu_branch s t` THEN REWRITE_TAC[ht_bu_branch;ht_claim_regs] THEN HT_READ_FRAME_TAC);;
