(* The general driver needs the t handler only. Once the declaration and
   theorem stores are live, the rest of the fallback is read-only. *)
needs "../outer-proof/end_check.ml";;

let ht_beta_sequent = new_definition
 `ht_beta_sequent =
      ([]:term list,Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool) === Var "p" Bool)`;;

let ht_proof_aux = new_definition
 `ht_proof_aux ctx pc cells ends room limit code
     (a:int64,bs:byte list,tys:type list,tms,db,ns:(num list)list,pending:ht_rule option)
     ps s <=>
    ps = ([]:(num#num)list) /\
    bytes_loaded s (word(pc+5422)) ht_claims_mc /\
    bytes_loaded s (word(pc+6054)) ht_target_mc /\
    bytes_loaded s (word(pc+6439)) code /\
    ht_proof_store ctx cells ends room limit tms db s`;;

let ht_check_state = new_definition
 `ht_check_state pc stack layout classes areas cells ends room limit code keep =
     ht_ready pc stack layout classes
       (ht_queue_aux layout pc areas
         (ht_proof_aux (FST layout) pc cells ends room limit code)) keep`;;

let HT_CHECK_DROP_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ read RBX t = read RBX s /\
        read R12 t = read R12 s /\ read R13 t = read R13 s`,
  HT_READ_FRAME_TAC);;

let HT_CHECK_DROP = prove
 (`!pc stack ctx a xs k q rest s post.
    ~(word k:int64 = word 0) /\ ~(word k:int64 = word 116) /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+5422)) ht_claims_mc /\
    ht_claim_call a xs k pc stack ctx 54 s /\ ht_tail_span q rest s /\
    (!t. ht_drive_resume q rest pc stack ctx (word 0) t /\ read memory t = read memory s
         ==> post t) ==>
    eventually x86 post s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_claim_call;ht_tail_span] THEN
  STRIP_TAC THEN HT_CHAIN_TAC(SPECL [`word k:int64`;`pc+5422`] HT_CLAIMS_ENTRY) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  HT_CHAIN_TAC(SPECL [`pc+5422`;`word_sub stack (word 8):int64`;`word(pc+54):int64`]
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

let ht_t_contract = new_definition
 `ht_t_contract pc stack ctx state_ok keep <=>
    !st bs a c xs rest.
      ht_term_live st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest) /\
      val c = 116 ==>
      hoare x86
       (\s. ht_claim_call (word_add a (word 1)) xs 116 pc stack ctx 54 s /\
            ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_set_advance (CONS 116 (MAP val xs)) st = SOME st' /\
                state_ok (word_add a (word(2 + LENGTH xs))) rest st' s))`;;

let HT_CHECK_BYTES = prove
 (`!pc stack layout classes areas cells ends room limit code keep a bs st s.
    ht_check_state pc stack layout classes areas cells ends room limit code keep a bs st s ==>
    bytes_loaded s (word pc) ht_drive_mc /\ bytes_loaded s (word(pc+5422)) ht_claims_mc /\ keep s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_check_state;ht_ready;ht_queue_aux;ht_proof_aux;ht_static] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CHECK_OPCODE = prove
 (`!bs c xs rest. ht_take_record bs = SOME(c,xs,rest) /\ ~(val c = 116) ==>
       ~(word(val c):int64 = word 0) /\ ~(word(val c):int64 = word 116)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_RECORD_OPCODE) ASSUME_TAC) THEN
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH_RULE `8 <= 64`] THEN
  MP_TAC (ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_8;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `x < 256 ==> x < 18446744073709551616`]);;

