(* Only t needs the validator. EOF checks the last archived statement
   and pending tag, and other opcodes reject. *)
needs "../../proof/inst_skip.ml";;

let ht_i_eof_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep.
    ht_space layout /\ (!s t. read memory t = read memory s ==> keep s ==> keep t) ==>
    !st a. hoare x86
     (\s. ht_i_call a [] 0 pc stack (FST layout) 77 s /\
          ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep a [] st s)
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
          read RSP s = stack /\ keep s /\
          ht_drive_verdict ht_beta_sequent (ht_finish_state st) (read RAX s))`;;

let HT_I_EOF = prove
 (ht_i_eof_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare;ht_i_state;ht_ready;ht_queue_aux;ht_link_aux;ht_i_aux;ht_proof_aux;
              ARITH_RULE `(pc+568)+5422=pc+5990`;ARITH_RULE `(pc+568)+6054=pc+6622`;
              ht_i_call;ht_beta_sequent] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`a:int64`;`s:x86state`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_stash] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_stash`)) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP HT_GOAL_VIEW (CONJ th h)))) THEN
  let ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm)) in
  HT_CALL_TAC(SPECL [`pc+5990`;`word_sub stack (word 8):int64`;ctx;`word(pc+77):int64`;
    `read memory s`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;
    vsubst [ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s`] HT_CLAIMS_EOF) THENL
   [ASM_REWRITE_TAC[ht_at_end;ARITH_RULE `(pc+5990)+632 = pc+6622`] THEN
    MAP_EVERY EXISTS_TAC [`cells:int64`;`ends:int64`;`room:num`;`limit:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE
    `word_add (word_sub (s:int64) (word 8)) (word 8) = s`] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ht_static pc classes s` THEN
    REWRITE_TAC[ht_static;bytes_loaded;READ_COMPONENT_COMPOSE] THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[]]);;

let HT_I_DROP = prove
 (`!pc stack ctx a xs k q rest s post.
    ~(word k:int64 = word 0) /\ ~(word k:int64 = word 116) /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+5990)) ht_claims_mc /\
    ht_i_call a xs k pc stack ctx 54 s /\ ht_tail_span q rest s /\
    (!t. ht_drive_resume q rest pc stack ctx (word 0) t /\ read memory t = read memory s
         ==> post t) ==>
    eventually x86 post s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_call;ht_tail_span] THEN
  STRIP_TAC THEN HT_CHAIN_TAC(SPECL [`word k:int64`;`pc+5990`] HT_CLAIMS_ENTRY) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  HT_CHAIN_TAC(SPECL [`pc+5990`;`word_sub stack (word 8):int64`;`word(pc+54):int64`]
        HT_CLAIMS_REJECT) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_CHECK_DROP_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_drive_resume;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
    WORD_RULE `word_add (word_sub (s:int64) (word 8)) (word 8) = s`]);;

let ht_i_t_contract = new_definition
 `ht_i_t_contract pc stack ctx state_ok keep <=>
    !st bs a c xs rest.
      ht_term_live st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest) /\
      val c = 116 ==>
      hoare x86
       (\s. ht_i_call (word_add a (word 1)) xs 116 pc stack ctx 54 s /\
            ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_set_advance (CONS 116 (MAP val xs)) st = SOME st' /\
                state_ok (word_add a (word(2 + LENGTH xs))) rest st' s))`;;

let HT_I_NOT_CLAIM = prove
 (`!k. k = 83 \/ k = 84 ==> ~(k = 116)`, ARITH_TAC);;

let ht_i_final = new_definition
 `ht_i_final pc stack ctx run keep target <=>
    !st a. hoare x86
     (\s. ht_i_call a [] 0 pc stack ctx 77 s /\ run a [] st s)
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
          read RSP s = stack /\ keep s /\
          ht_drive_verdict target (ht_finish_state st) (read RAX s))`;;

let ht_i_driver_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep target.
    ht_i_final pc stack (FST layout)
      (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) keep target /\
    ht_sq_place pool layout pc stack classes base cap cells ends room limit code /\
    (!s t. ht_protected (ht_sq_writes (word_sub stack (word 8)) (FST layout) base cap) s t ==>
           keep s ==> keep t) /\
    (!s t. read memory t = read memory s ==> keep s ==> keep t) /\
    ht_i_stable stack (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) /\
    ht_i_t_contract pc stack (FST layout)
      (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) keep ==>
    ht_claim_contract T pc stack (FST layout)
      (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep)
      keep target`;;

let HT_I_DRIVER = prove
 (ht_i_driver_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_claim_contract;ht_policy_live] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "final" o REWRITE_RULE[ht_i_final]) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place")
    (CONJUNCTS_THEN2 (LABEL_TAC "preserve") (CONJUNCTS_THEN2 (LABEL_TAC "keep")
      (CONJUNCTS_THEN2 (LABEL_TAC "skip" o MATCH_MP HT_THROUGH_SQ)
                       (LABEL_TAC "claim" o REWRITE_RULE[ht_i_t_contract]))))) THEN
  USE_THEN "place" (fun p -> USE_THEN "preserve" (fun f ->
    LABEL_TAC "queue" (SPEC `areas:(int64#num)list` (MATCH_MP HT_SQ_STEP (CONJ p f))))) THEN
  USE_THEN "place" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_place] o CONJUNCT1 o
    REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF]) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hoare] THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    USE_THEN "skip" (fun th -> MATCH_MP_TAC(SPECL [`a:int64`;`[]:byte list`;`0`;`77`;
      `a:int64`;`[]:byte list`;`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `s:x86state`] th)) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    USE_THEN "final" (MATCH_MP_TAC o SPEC `u:x86state` o REWRITE_RULE[hoare] o SPEC_ALL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `val(c:byte) = 83 \/ val c = 84` THENL
   [ASM_SIMP_TAC[HT_POLICY_NONCLAIM;HT_I_NOT_CLAIM] THEN
    USE_THEN "queue" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[hoare;ht_policy_advance] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "skip" (fun th -> MATCH_MP_TAC(SPECL [`word_add a (word 1):int64`;`xs:byte list`;
    `val(c:byte)`;`54`;`a:int64`;`bs:byte list`;
    `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
    `s:x86state`] th)) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(c:byte) = 116` THENL
   [REMOVE_THEN "claim" (MP_TAC o SPECL
     [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`]) THEN
    ASM_REWRITE_TAC[hoare] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(c:byte) = 116`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_I_BYTES o
      check (fun th -> is_comb(concl th) && rand(concl th) = `u:x86state`)) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC
    (MATCH_MP HT_CHECK_OPCODE (CONJ th h)))) THEN
  MATCH_MP_TAC HT_I_DROP THEN
  MAP_EVERY EXISTS_TAC [`pc:num`;`stack:int64`;
    mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm));
    `word_add a (word 1):int64`;`xs:byte list`;`val(c:byte)`;
    `word_add a (word(2 + LENGTH(xs:byte list))):int64`;`rest:byte list`] THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_drive_resume]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN USE_THEN "keep" (fun th ->
    FIRST_ASSUM (fun h -> MATCH_MP_TAC(MATCH_MP th h))) THEN ASM_REWRITE_TAC[]);;

let ht_i_fallback_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep.
    ht_sq_place pool layout pc stack classes base cap cells ends room limit code /\
    (!s t. ht_protected (ht_sq_writes (word_sub stack (word 8)) (FST layout) base cap) s t ==>
           keep s ==> keep t) /\
    (!s t. read memory t = read memory s ==> keep s ==> keep t) /\
    ht_i_stable stack (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) /\
    ht_i_t_contract pc stack (FST layout)
      (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) keep ==>
    ht_claim_contract T pc stack (FST layout)
      (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep)
      keep ht_beta_sequent`;;

let HT_I_FALLBACK = prove
 (ht_i_fallback_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_I_DRIVER THEN
  ASM_REWRITE_TAC[ht_i_final] THEN MATCH_MP_TAC HT_I_EOF THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_place] o CONJUNCT1 o
    REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_sq_place`)));;

let ht_i_prefix_spec =
 `!pool areas bs a pc stack ra b x y layout classes base cap cells ends room limit code.
    ht_queue_boot a bs layout pc stack classes (ht_i_areas (FST layout) base cap areas) /\
    ht_i_place layout pc stack base cap cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_sq_place pool layout pc (word_sub stack (word 24)) classes base cap cells ends room limit code /\
    ht_i_t_contract pc (word_sub stack (word 24)) (FST layout)
      (ht_i_state pool pc (word_sub stack (word 24)) layout classes areas base cap cells ends room limit code (ht_drive_saved stack ra b x y))
      (ht_drive_saved stack ra b x y)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_i_blank (FST layout) pc base cap cells ends room limit code s /\ ht_projection_blank pool s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_I_PREFIX = prove
 (ht_i_prefix_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_I_LINK_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`areas:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_I_FALLBACK THEN ASM_REWRITE_TAC[HT_CHECK_SAVED] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_sq_place`)) THEN ASM_MESON_TAC[HT_SAVED];
    MATCH_MP_TAC HT_I_STABLE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_queue_boot]]);;
