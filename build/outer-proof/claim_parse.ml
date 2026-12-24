(* The actual t path up to the private boundary write. No validator is
   needed to reject an illegal queue state, overflow or a malformed ID. *)
needs "../outer-proof/claim_frame.ml";;

let HT_CLAIM_SPACE_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ read RBX t = read RBX s /\
        read R12 t = read R12 s /\ read R13 t = read R13 s /\
        read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s`,
  HT_READ_FRAME_TAC);;

let ht_claim_regs = new_definition
 `ht_claim_regs s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s`;;

let ht_claim_open_spec =
 `!pc ctx pending n limit cells ends used room nm tbl a len.
    n < 2 EXP 64 /\ limit < 2 EXP 64 /\ used < 2 EXP 64 /\ room < 2 EXP 64
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word len /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = pending /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
          ht_boundary ends n s = word used)
     (\s. if ~(pending = word 0) /\ n < limit /\ used < room
          then read RIP s = word(pc + 105) /\ read RAX s = word used /\
               C_ARGUMENTS [a;word len;tbl;word nm;word_add cells (word(8*used));word(room-used)] s
          else read RIP s = word(pc + 222))
     (\s t. ht_claim_regs s t /\ read RSP t = read RSP s /\ read memory t = read memory s)`;;

let HT_CLAIM_OPEN = prove
 (ht_claim_open_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`pending:int64`;`n:num`;`limit:num`;`cells:int64`;
    `ends:int64`;`used:num`;`room:num`;`nm:num`;`tbl:int64`] HT_CLAIMS_SPACE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(LABEL_TAC "space") THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word 116:int64`;`pc:num`] HT_CLAIMS_ENTRY) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE[])
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  REMOVE_THEN "space" (MP_TAC o SPEC `u:x86state`) THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_boundary;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_boundary;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_CLAIM_SPACE_FRAME)) THEN
  REWRITE_TAC[ht_claim_regs;C_ARGUMENTS] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_parse_writes = new_definition
 `ht_parse_writes (stack:int64) (base:int64) cap =
     [(word_sub stack (word 96),96);(base,8*cap)]`;;

let HT_PARSE_FRAME = prove
 (`!stack base cap s t.
    (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 96),96);
                  memory :> bytes(base,8*cap)]) s t ==>
    ht_claim_regs s t /\ ht_protected (ht_parse_writes stack base cap) s t`,
  REWRITE_TAC[ht_claim_regs;ht_parse_writes] THEN REPEAT GEN_TAC THEN
  REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN CONJ_TAC THENL
    [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let HT_PARSE_LENGTH_FRAME = prove
 (`!s t. (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_claim_regs s t /\ read RSP t = read RSP s /\ read RAX t = read RAX s /\
        read RCX t = read RCX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_PARSE_KEEP = prove
 (`!s t u writes. ht_claim_regs s t /\ ht_protected writes s t /\
    ht_claim_regs t u /\ read memory u = read memory t ==>
    ht_claim_regs s u /\ ht_protected writes s u`,
  REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let ht_parse_space = new_definition
 `ht_parse_space pc stack a bs tbl base cap <=>
    ALL (nonoverlapping (word_sub stack (word 96),96))
      [(word pc,LENGTH ht_claims_mc);(a,LENGTH(bs:byte list));(tbl,512)] /\
    ALL (nonoverlapping (base,8*cap))
      [(word pc,LENGTH ht_claims_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 96),104)]`;;

let ht_claim_parse_spec =
 `!bs a tbl tms cells used cap pc stack.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tms < 2 EXP 64 /\ cap <= 2 EXP 61 /\
    ht_parse_space pc stack a bs tbl (word_add cells (word(8*used))) cap
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_claims_mc /\ read RIP s = word(pc+105) /\
           read RSP s = stack /\ read RAX s = word used /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tms);
                         word_add cells (word(8*used));word cap] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. bytes_loaded s (word pc) ht_claims_mc /\ read RSP s = stack /\
           (read RIP s = word(pc+222) \/
             read RIP s = word(pc+123) /\ read RCX s = word used /\
             ?ids h p. ht_slot_list (LENGTH tms) (MAP val bs) = SOME ids /\
                LENGTH ids <= cap /\ read RAX s = word(LENGTH ids) /\
                ht_interval cells used ids s /\ ht_sequent_ids tms ids (h,p)))
      (\s t. ht_claim_regs s t /\
             ht_protected (ht_parse_writes stack (word_add cells (word(8*used))) cap) s t)`;;

let HT_CLAIM_PARSE = prove
 (ht_claim_parse_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_parse_space] THEN DISCH_TAC THEN
  let base = `word_add cells (word(8*used)):int64` in
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`LENGTH(tms:term list)`;base;
    `cap:num`;`pc:num`;`stack:int64`;`used:num`] HT_CLAIMS_DECODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> FIRST_X_ASSUM STRIP_ASSUME_TAC THEN LABEL_TAC "decode" th) THEN
   REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN REMOVE_THEN "decode" HT_CHAIN_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_PARSE_FRAME)) THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_claims_mc` ASSUME_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_parse_writes stack (word_add cells (word(8*used))) cap`;`s:x86state`] THEN
    ASM_REWRITE_TAC[GSYM bytes_loaded;ht_input] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN REWRITE_TAC[ht_parse_writes;ALL] THEN
    REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`read RAX t`] HT_CLAIMS_LENGTH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_PARSE_LENGTH_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  CONJ_TAC THENL [ALL_TAC;MATCH_MP_TAC HT_PARSE_KEEP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE] o
     check (fun th -> concl th = `bytes_loaded t (word pc) ht_claims_mc`)) THEN
  ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  MP_TAC(SPECL [`tms:term list`;`MAP val (bs:byte list)`;`cells:int64`;`used:num`;`cap:num`;
                `t:x86state`] HT_CLAIMS_CANDIDATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ids:num list`;`h:term list`;`p:term`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ht_interval;ht_arena;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_interval;ht_arena;READ_COMPONENT_COMPOSE]);;

let HT_PARSE_PRE = prove
 (`!s t u writes. ht_claim_regs s t /\ read memory t = read memory s /\
    ht_claim_regs t u /\ ht_protected writes t u ==>
    ht_claim_regs s u /\ ht_protected writes s u`,
  REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let ht_claim_read_spec =
 `!bs a tbl tms cells ends used room n limit pending pc stack ctx.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tms < 2 EXP 64 /\
    n <= limit /\ limit < 2 EXP 61 /\ used <= room /\ room <= 2 EXP 61 /\
    ht_parse_space pc stack a bs tbl (word_add cells (word(8*used))) (room-used)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = pending /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
          ht_boundary ends n s = word used /\ ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. bytes_loaded s (word pc) ht_claims_mc /\ read RSP s = stack /\
          (read RIP s = word(pc+222) \/
           read RIP s = word(pc+123) /\ read RCX s = word used /\
           ~(pending = word 0) /\ n < limit /\ used < room /\
           ?ids h p. ht_slot_list (LENGTH tms) (MAP val bs) = SOME ids /\
              used + LENGTH ids <= room /\ read RAX s = word(LENGTH ids) /\
              ht_interval cells used ids s /\ ht_sequent_ids tms ids (h,p)))
     (\s t. ht_claim_regs s t /\
            ht_protected (ht_parse_writes stack (word_add cells (word(8*used))) (room-used)) s t)`;;

let HT_CLAIM_READ = prove
 (ht_claim_read_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`pending:int64`;`n:num`;`limit:num`;`cells:int64`;
    `ends:int64`;`used:num`;`room:num`;`LENGTH(tms:term list)`;`tbl:int64`;`a:int64`;
    `LENGTH(bs:byte list)`] HT_CLAIM_OPEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_claims_mc` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  REMOVE_THEN "result" MP_TAC THEN COND_CASES_TAC THENL
   [STRIP_TAC;DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]] THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`tms:term list`;`cells:int64`;
    `used:num`;`room-used:num`;`pc:num`;`stack:int64`] HT_CLAIM_PARSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "parse") STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_PARSE_PRE THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "parse" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ids:num list`;`h:term list`;`p:term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
