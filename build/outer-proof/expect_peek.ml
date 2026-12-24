(* The comparison cursor spans both the node lookup and key decoder.
   The only possible write is in the later two-child case. *)
needs "../outer-proof/expect_load.ml";;

let ht_ex_cursor = new_definition
 `ht_ex_cursor ctx stack ptr n depth s <=>
    read RDI s = ctx /\ read RSP s = stack /\ read RSI s = ptr /\ read R11 s = word n /\
    read R14 s = word depth /\ read R15 s = ht_visit_area stack`;;

let HT_EX_LOAD_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RAX;R8;R10;R11;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read memory t = read memory s /\ read RDI t = read RDI s /\ read RSP t = read RSP s /\
        read R14 t = read R14 s /\ read R15 t = read R15 s /\ read RDX t = read RDX s`,
  REWRITE_TAC[SOME_FLAGS] THEN HT_READ_FRAME_TAC);;

let HT_EX_MAP_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read memory t = read memory s /\ read RDI t = read RDI s /\ read RSP t = read RSP s /\
        read R14 t = read R14 s /\ read R15 t = read R15 s /\ read RSI t = read RSI s /\
        read R11 t = read R11 s /\ read R10 t = read R10 s`,
  REWRITE_TAC[SOME_FLAGS] THEN HT_READ_FRAME_TAC);;

let ht_ex_peek_spec =
 `!pc ctx stack ptr n depth d i k tok kids w mem orig.
    SUC n < 2 EXP 64 /\ ht_ex_map pc d k tok kids ==>
    hoare x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+34) /\
          read memory s = mem /\ ht_claim_regs orig s /\ ht_ex_cursor ctx stack ptr (SUC n) depth s /\
          read RDX s = word d /\ read RAX s = i /\
          read (memory :> bytes16 ptr) s = w /\ ht_ex_read ctx d i s = k)
     (\s. read memory s = mem /\ ht_claim_regs orig s /\ ht_ex_cursor ctx stack (word_add ptr (word 2)) n depth s /\
          read R10 s = word_zx w /\ ht_ex_emit pc tok kids s)`;;

let HT_EX_PEEK = prove
 (ht_ex_peek_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare;ht_claim_regs;ht_ex_cursor;ht_ex_map;ht_ex_read] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "map"))) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC (MATCH_MP (SPECL [`pc:num`;`ctx:int64`;`d:num`;`i:int64`;`k:int64`;
    `read (memory :> bytes64 (word_add ctx (word d))) s`;`ptr:int64`;`w:int16`;`n:num`]
    HT_EX_LOAD) (ASSUME `SUC n < 2 EXP 64`)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_EX_LOAD_KEEP)) THEN
  USE_THEN "map" HT_CHAIN_TAC THENL
   [FIRST_ASSUM (UNDISCH_TAC o concl o check (fun th -> fst(strip_comb(concl th)) = `bytes_loaded`)) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_EX_MAP_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;
