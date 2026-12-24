(* The two phases share only the interned suffix ID, updated dictionary
   and decoded absolute slot. No theorem content comes from a label. *)
needs "../outer-proof/slash_commit.ml";;

let ht_slash_area = new_definition
 `ht_slash_area stack base cap heads =
    [(word_sub stack (word 48):int64,48);(base:int64,16*cap);(heads:int64,8*2 EXP 28)]`;;

let ht_slash_writes = new_definition
 `ht_slash_writes stack ctx base cap heads ids =
    APPEND (ht_slash_area stack base cap heads)
      [(word_add ctx (word 320):int64,8);(ids:int64,8*(cap+1))]`;;

let HT_SLASH_READ_EFFECT = prove
 (`!stack base cap heads s t. ht_slash_frame stack base cap heads s t ==>
    ht_claim_regs s t /\ ht_protected (ht_slash_area stack base cap heads) s t`,
  REWRITE_TAC[ht_slash_frame;ht_claim_regs;ht_slash_area] THEN
  REPEAT GEN_TAC THEN REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
    CONJ_TAC THENL [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let HT_SLASH_JOIN = prove
 (`!stack ctx base cap heads ids s u t.
    ht_claim_regs s u /\ ht_protected (ht_slash_area stack base cap heads) s u /\
    ht_claim_regs u t /\ ht_protected [(word_add ctx (word 320),8);(ids,8*(cap+1))] u t ==>
    ht_claim_regs s t /\ ht_protected (ht_slash_writes stack ctx base cap heads ids) s t`,
  REWRITE_TAC[ht_claim_regs;ht_protected;ht_slash_writes;ALL_APPEND] THEN MESON_TAC[]);;

let HT_SLASH_KEEP = prove
 (`!pc stack ctx base cap heads ids ra names ns s t.
    ht_label_space ctx base cap heads ids /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(stack,8);(ctx,352);(ids,8*(cap+1))]
      (ht_slash_area stack base cap heads) /\
    ht_label_fields ctx base cap heads ids s /\ ht_marked names ids cap ns s /\
    bytes_loaded s (word pc) ht_slash_mc /\ read (memory :> bytes64 stack) s = ra /\
    ht_protected (ht_slash_area stack base cap heads) s t ==>
    ht_label_fields ctx base cap heads ids t /\ ht_marked names ids cap ns t /\
    bytes_loaded t (word pc) ht_slash_mc /\ read (memory :> bytes64 stack) t = ra`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC THEN
  let writes = `ht_slash_area stack base cap heads` in
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_LABEL_FIELDS_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;writes] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ALL (nonoverlapping (ctx,352)) (ht_slash_area stack base cap heads)` THEN
    REWRITE_TAC[ht_slash_area;ALL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_slash_area;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_MARKED_KEEP THEN MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC writes THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [writes;`s:x86state`] THEN ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded];
    MP_TAC(SPECL [writes;`s:x86state`;`t:x86state`;`stack:int64`;`8`] HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ARITH]]);;

let ht_slash_site = new_definition
 `ht_slash_site pc stack ctx a len tbl base cap heads ids <=>
    ht_label_space ctx base cap heads ids /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(stack,8)]
      [(ctx,352);(ids,8*(cap+1))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(stack,8);(ctx,352);(ids,8*(cap+1))]
      (ht_slash_area stack base cap heads) /\
    ALLPAIRS nonoverlapping [(a:int64,len);(tbl:int64,512)] (ht_slash_area stack base cap heads) /\
    ALL (nonoverlapping (word_sub stack (word 48),56)) [(base,16*cap);(heads,8*(2 EXP 28))]`;;

let ht_slash_spec =
 `!bs a tbl n pc stack ctx ra ns base cap heads ids.
    ht_slash_site pc stack ctx a (LENGTH bs) tbl base cap heads ids /\
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_slash_mc /\ read RIP s = word pc /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_labels ctx base cap heads ids ns s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?x. ht_read_name n ns (CONS 47 (MAP val bs)) = SOME x /\
                ht_labels ctx base cap heads ids (CONS x ns) s))
      (\s t. ht_claim_regs s t /\ ht_protected (ht_slash_writes stack ctx base cap heads ids) s t)`;;

let HT_SLASH = prove
 (ht_slash_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_slash_site] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_labels ctx base cap heads ids ns s` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_labels]) THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;`pc:num`;`stack:int64`;
    `ctx:int64`;`ra:int64`;`names:num->string->bool`;`ks:int64 list`;`base:int64`;`cap:num`;
    `heads:int64`] HT_SLASH_READ) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_dictionary`)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_label_space] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_label_space`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ALLPAIRS;ht_slash_area;ALL]) THEN
    ASM_REWRITE_TAC[ALLPAIRS;ht_slash_area;ALL];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_label_fields] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_label_fields`)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_dictionary`)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "read")
     (STRIP_ASSUME_TAC o MATCH_MP HT_SLASH_READ_EFFECT)) THEN
  REMOVE_THEN "read" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_protected (ht_slash_area stack base cap heads) s u` THEN
    REWRITE_TAC[ht_slash_writes;ht_protected;ALL_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`u:x86state`,`t:x86state`] (SPEC_ALL HT_SLASH_KEEP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ids:int64`;`cap:num`;`ra:int64`;`i:num`;
      `names:num->string->bool`;`ks:int64 list`;`zs:byte list`;`base:int64`;`heads:int64`;
      `ns:(num list)list`] HT_SLASH_COMMIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_distance] o MATCH_MP HT_ABS_INDEX o
      REWRITE_RULE[HT_DECODE_SLOT]) THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_claim_regs];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status")))
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  CONJ_TAC THENL
   [REMOVE_THEN "status" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN EXISTS_TAC `MAP val (zs:byte list)` THEN
    ASM_REWRITE_TAC[HT_READ_NAME] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_abs_index] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_abs_index`)) THEN
    MAP_EVERY EXISTS_TAC [`MAP val (bs:byte list)`;`d:num`] THEN ASM_REWRITE_TAC[MAP_EQ_NIL];
    MATCH_MP_TAC (SPEC_ALL HT_SLASH_JOIN) THEN ASM_REWRITE_TAC[]]);;
