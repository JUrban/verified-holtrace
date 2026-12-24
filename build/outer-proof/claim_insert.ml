(* The uncommitted interval is disjoint from all earlier claims.
   Publishing its boundary does not yet change the live theorem count. *)
needs "../outer-proof/claim_parse.ml";;

let ht_claim_buffers = new_definition
 `ht_claim_buffers (stack:int64) (cells:int64) (ends:int64) room limit <=>
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    nonoverlapping (cells,8*room) (ends,8*(limit+1)) /\
    nonoverlapping (cells,8*room) (word_sub stack (word 96),104) /\
    nonoverlapping (ends,8*(limit+1)) (word_sub stack (word 96),104)`;;

let ht_ready_writes = new_definition
 `ht_ready_writes (stack:int64) (ends:int64) n =
    [(word_sub stack (word 16),16);(word_add ends (word(8*SUC n)),8)]`;;

let ht_parse_archive_spec =
 `!stack cells ends room limit used tms db s t.
    ht_claim_buffers stack cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_archive cells ends used tms db s /\
    ht_protected (ht_parse_writes stack (word_add cells (word(8*used))) (room-used)) s t ==>
    ht_archive cells ends used tms db t`;;

let HT_PARSE_ARCHIVE = prove
 (ht_parse_archive_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_claim_buffers] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
  EXISTS_TAC `ht_parse_writes stack (word_add cells (word(8*used))) (room-used)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_parse_writes;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_ready_archive_spec =
 `!stack cells ends room limit used tms db s t ids hp.
    ht_claim_buffers stack cells ends room limit /\ used + LENGTH ids <= room /\ LENGTH db < limit /\
    ht_archive cells ends used tms db s /\
    ht_interval cells used ids s /\ ht_sequent_ids tms ids hp /\
    ht_protected (ht_ready_writes stack ends (LENGTH db)) s t /\
    ht_boundary ends (SUC (LENGTH db)) t = word(used + LENGTH ids) ==>
    ht_archive cells ends used tms db t /\
    ht_archive cells ends (used + LENGTH ids) tms (CONS hp db) t`;;

let HT_READY_ARCHIVE = prove
 (ht_ready_archive_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_claim_buffers] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_same_words (cells,8*room) s t /\
                ht_same_words (ends,8*(LENGTH(db:(term list#term)list)+1)) s t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `ht_ready_writes stack ends (LENGTH(db:(term list#term)list))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_ready_writes;ALL] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_archive cells ends used tms db t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ARCHIVE_ROOM THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`room:num`;`LENGTH(db:(term list#term)list)`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ARCHIVE_PUBLISH THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_INTERVAL_KEEP THEN MAP_EVERY EXISTS_TAC [`room:num`;`s:x86state`] THEN
  ASM_REWRITE_TAC[]);;

let HT_READY_FRAME = prove
 (`!stack ends n s t.
    (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 16),16)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ends (word(8*SUC n)))]) s t ==>
    ht_claim_regs s t /\ ht_protected (ht_ready_writes stack ends n) s t`,
  REWRITE_TAC[ht_claim_regs;ht_ready_writes] THEN REPEAT GEN_TAC THEN
  REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN CONJ_TAC THENL
    [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let ht_ready_call_spec =
 `!pc stack ctx ends n used count.
    n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
        [(word pc,LENGTH ht_claims_mc);(word_add ends (word(8*SUC n)),8)] /\
    nonoverlapping (word_add ends (word(8*SUC n)),8) (word pc,LENGTH ht_claims_mc) /\
    ALL (nonoverlapping (word(pc+632),LENGTH ht_target_mc)) (ht_ready_writes stack ends n)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          bytes_loaded s (word(pc+632)) ht_target_mc /\
          read RIP s = word(pc + 123) /\ read RSP s = stack /\ read RBX s = ctx /\
          read RCX s = word used /\ read RAX s = word count /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends)
     (\s. read RIP s = word(pc + 1017) /\ read RSP s = word_sub stack (word 16) /\
          read RDI s = ctx /\ read RSI s = word 1 /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word n /\
          ht_boundary ends (SUC n) s = word(used+count))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_ready_writes stack ends n) s t)`;;

let HT_READY_CALL = prove
 (ht_ready_call_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_CLAIMS_READY) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_READY_FRAME)) THEN
  HT_CHAIN_TAC(SPECL [`pc+632`;`word 1:int64`] HT_TARGET_ROUTE) THENL
   [ASM_REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_ready_writes stack ends n`;`s:x86state`] THEN
    ASM_REWRITE_TAC[GSYM bytes_loaded;ht_input];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[ARITH_RULE `pc + 632 + 385 = pc + 1017`] o
       CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE[])
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_boundary;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_boundary;READ_COMPONENT_COMPOSE;ARITH_RULE `(pc+632)+385 = pc+1017`];
    MATCH_MP_TAC HT_PARSE_KEEP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
    ASM_MESON_TAC[ht_claim_regs]]);;
