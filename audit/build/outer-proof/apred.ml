(* The domain and range of a subset predicate are checked against the
   canonical type IDs. Only the low half of the term reference is used. *)
needs "../outer-proof/aread.ml";;
needs "../../proof/predicate.ml";;

let ht_apred_mc = define_assert_from_elf "ht_apred_mc" "../apred.o"
 ([0x48;0x8b;0x53;0x60;0x4a;0x8b;0x14;0xf2;0x48;0x8b;0x73;0x78;
   0x48;0x8b;0x34;0xee;0x89;0xf6;0x48;0x8b;0x7b;0x20]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_predicate_mc))));;

let HT_APRED_EXEC = X86_MK_EXEC_RULE ht_apred_mc;;

let HT_AP_LOW = prove
 (`!i f. f < 2 EXP 31 ==> word_zx (word_zx (ht_ref i f):int32):int64 = word f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_ref] THEN
  TRANS_TAC EQ_TRANS `word_zx (word f:int32):int64` THEN
  CONJ_TAC THENL [BITBLAST_TAC;REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32]] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 32`]);;

let ht_ap_changes = new_definition
 `ht_ap_changes stack =
    MAYCHANGE [RIP;RSP;RDI;RSI;RDX;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_AP_KEEP = prove
 (`!stack s t. ht_ap_changes stack s t ==>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_ap_changes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let ht_ap_code_spec =
 `!names types ks f ft d dt base pc stack ra ctx tb mb u j node.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    types f ft /\ types d dt /\ u < 2 EXP 64 /\ j < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) [(word pc,99);(base,16*LENGTH ks)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_apred_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read R14 s = word u /\ read RBP s = word j /\
           read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
           read (memory :> bytes64 (word_add ctx (word 120))) s = mb /\
           read (memory :> bytes64 (word_add ctx (word 32))) s = base /\
           read (memory :> bytes64 (word_add tb (word(8*u)))) s = word d /\
           read (memory :> bytes64 (word_add mb (word(8*j)))) s = ht_ref node f /\
           ht_key_reads ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = if ft = Fun dt Bool then word 1 else word 0)
      (ht_ap_changes stack)`;;

let HT_AP_CODE = prove
 (ht_ap_code_spec,
  REWRITE_TAC[ht_ap_changes;ALL;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word u:int64) = u /\ val(word j:int64) = j` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  SUBGOAL_THEN `word_zx (word_zx (ht_ref node f):int32):int64 = word f` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AP_LOW THEN
    MP_TAC(MATCH_MP HT_GRAPH_BOUND
      (CONJ (ASSUME `ht_graph (ht_tykey names) types ks`)
            (ASSUME `(types:num->type->bool) f ft`))) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_key_reads] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_APRED_EXEC (1--6) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_apred_mc,HT_APRED_EXEC,22,ht_predicate_mc,REWRITE_RULE[ht_key_reads] HT_PREDICATE)
   [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;`f:num`;`ft:type`;
    `d:num`;`dt:type`;`base:int64`;`pc+22`;`stack:int64`;`ra:int64`] 7 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_apred_spec =
 `!layout tys tms u j ty p pc stack ra.
    ht_space layout /\ LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_slot tys u ty /\ ht_slot tms j p /\
    nonoverlapping (word_sub stack (word 8),8) (word pc,99) /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_regions layout)
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_apred_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = FST layout /\ read R14 s = word u /\ read RBP s = word j /\
           ht_decls layout tys tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = if typeof p = Fun ty Bool then word 1 else word 0)
      (ht_ap_changes stack)`;;

let HT_APRED_MACHINE = prove
 (ht_apred_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ensures;FST;ht_space;ht_regions;ALL] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_decls;ht_types_store;ht_dictionary;ht_type_fields;ht_terms_store;ht_term_fields] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NAMES_STORE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_STORAGE_READS) THEN
  SUBGOAL_THEN `ht_type_slot types ty
    (read (memory :> bytes64 (word_add tb (word(8*u)))) s)`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_slot]) THENL
   [MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`tys:type list`;`tys':int64 list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_reference types nodes p
    (read (memory :> bytes64 (word_add mb (word(8*j)))) s)`
    (X_CHOOSE_THEN `node:num` (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC) o REWRITE_RULE[ht_reference]) THENL
   [MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`tms:term list`;`tms':int64 list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
                `f:num`;`typeof p`;`d:num`;`ty:type`;`tybase:int64`;`pc:num`;`stack:int64`;
                `ra:int64`;`ctx:int64`;`tb:int64`;`mb:int64`;`u:num`;`j:num`;`node:num`] HT_AP_CODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;
