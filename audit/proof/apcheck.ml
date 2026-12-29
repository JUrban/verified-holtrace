(* Load the current term slot and tail-call the two walks. *)
needs "../../proof/apcheck_graph.ml";;

let ht_apcheck_mc = define_assert_from_elf "ht_apcheck_mc" "../apcheck.o"
 ([0x48;0x89;0xc1;0x4c;0x8b;0x43;0x78;0x4d;0x8b;0x04;0xe8;0x49;
   0xc1;0xe8;0x20;0x48;0x8b;0x7b;0x20;0x48;0x8b;0x73;0x40;0x48;
   0x8b;0x13]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_acover_mc))));;

let HT_APCHECK_EXEC = X86_MK_EXEC_RULE ht_apcheck_mc;;
let HT_APC_COVER_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_apcheck_mc ht_acover_mc 26;;

let ht_apc_open = new_definition
 `ht_apc_open = MAYCHANGE [RIP;R8;RDI;RSI;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_APC_KEEP = prove
 (`!s t. ht_apc_open s t ==> ht_claim_regs s t /\ read RSP t = read RSP s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_apc_open;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_APC_OPEN = prove
 (`!pc ctx nb tb mb slots j packed i. j < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apcheck_mc /\ read RIP s = word pc /\
          read RBX s = ctx /\ read RBP s = word j /\ read RAX s = i /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add slots (word(8*j)))) s = packed)
     (\s. read RIP s = word(pc+26) /\ read RDI s = tb /\ read RSI s = mb /\
          read RDX s = nb /\ read R8 s = word_ushr packed 32 /\ read RCX s = i)
     ht_apc_open`,
  REWRITE_TAC[ht_apc_open;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  X86_SIM_TAC HT_APCHECK_EXEC (1--7));;

let ht_apcheck_spec =
 `!pc area ra layout prior old tys tms j p i vs.
    ht_space layout /\ ht_slot tms j p /\ LENGTH tms < 2 EXP 64 /\
    ht_known_clear layout [(ht_visit_area area,3145768)] /\
    nonoverlapping (word(pc+26),659) (ht_visit_area area,3145768) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_apcheck_mc /\ read RIP s = word pc /\
          read RBX s = FST layout /\ read RBP s = word j /\ read RAX s = i /\
          read RSP s = word_add area (word 40) /\
          read (memory :> bytes64 (word_add area (word 40))) s = ra /\
          ht_known (ht_add_graph prior (val i) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)
     (\s. read RIP s = ra /\ read RSP s = word_add area (word 48) /\ ht_ac_flag (ht_ac_closed vs p) s /\
          ht_known (ht_add_graph prior (val i) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)
     (\s t. ht_claim_regs s t /\ ht_protected [(ht_visit_area area,3145768)] s t)`;;

let HT_APCHECK_MACHINE = prove
 (ht_apcheck_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_APC_COVER_BYTES) THEN
  MP_TAC(INST [`pc+26`,`pc:num`] (SPEC_ALL HT_PC_PREPARE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`] (SPEC_ALL HT_APC_OPEN)) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_APC_KEEP)) THEN
  MP_TAC(INST [`pc+26`,`pc:num`;`area:int64`,`base:int64`;
    `word_ushr (packed:int64) 32`,`tm:int64`] (SPEC_ALL HT_ACOVER_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[ht_ac_entry] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_protected [(ht_visit_area area,3145768)] s u` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE;ASSUME `read memory t = read memory s`]) THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`[(ht_visit_area area,3145768)]`] THEN
  ASM_REWRITE_TAC[]);;
