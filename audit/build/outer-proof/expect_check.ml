(* The comparison consumes exactly one token. Match the available
   children to the continuation at the instruction after the branch. *)
needs "../outer-proof/expect_push.ml";;

let ht_ex_branch = new_definition
 `ht_ex_branch s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read RAX t = read RAX s /\ read RDX t = read RDX s /\ read R8 t = read R8 s /\
    read R9 t = read R9 s /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read R11 t = read R11 s /\ read R14 t = read R14 s /\
    read R15 t = read R15 s /\ read memory t = read memory s`;;

let HT_EX_BRANCH = prove
 (`!s t. (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_ex_branch s t`,
  REWRITE_TAC[ht_ex_branch] THEN HT_READ_FRAME_TAC);;

let ht_ex_action = new_definition
 `ht_ex_action pc (children:(num#int64)list) s <=>
    (if children = [] then read RIP s = word(pc+272)
     else read RDX s = word(FST(HD children)) /\ read RAX s = SND(HD children) /\
          (if TL children = [] then read RIP s = word(pc+231)
           else TL(TL children) = [] /\ read RIP s = word(pc+191) /\
                read R8 s = word(FST(HD(TL children))) /\ read R9 s = SND(HD(TL children))))`;;

let ht_ex_check_spec =
 `!pc ctx stack ptr n depth tok kids w mem orig.
    tok < 65536 ==>
    hoare x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read memory s = mem /\ ht_claim_regs orig s /\
          ht_ex_cursor ctx stack ptr n depth s /\
          read R10 s = word_zx (w:int16) /\ ht_ex_emit pc tok kids s)
     (\s. read memory s = mem /\ ht_claim_regs orig s /\ ht_ex_cursor ctx stack ptr n depth s /\
          (read RIP s = word(pc+306) \/ val w = tok /\ ht_ex_action pc kids s))`;;

let HT_EX_CHECK = prove
 (ht_ex_check_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare;ht_claim_regs;ht_ex_cursor;ht_ex_emit;ht_ex_action] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  let enter off =
    STRIP_TAC THEN MP_TAC(SPECL [`pc:num`;off;`tok:num`;`w:int16`] HT_EX_COMPARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] in
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [enter `267`;COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL [enter `226`;enter `186`]]);;
