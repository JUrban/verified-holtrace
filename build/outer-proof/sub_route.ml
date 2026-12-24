(* The S/T decoder changes only the pending fields and its own
   scratch. Each success witnesses an actual ht_advance step. *)
needs "../outer-proof/sub_queue.ml";;
needs "../outer-proof/queue_route.ml";;

let ht_sq_writes = new_definition
 `ht_sq_writes stack ctx base cap =
    [(word_sub stack (word 104):int64,104);(word_add ctx (word 152):int64,24);
     (word_add ctx (word 304),8);(base:int64,8*cap)]`;;

let ht_sq_effect = new_definition
 `ht_sq_effect stack ctx base cap s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected (ht_sq_writes stack ctx base cap) s t`;;

let HT_SQ_EFFECT = prove
 (`!stack ctx base cap s t. ht_sq_frame stack ctx base cap s t ==> ht_sq_effect stack ctx base cap s t`,
  REWRITE_TAC[ht_sq_frame;ht_sq_effect;ht_sq_writes] THEN
  REPEAT GEN_TAC THEN
  REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN CONJ_TAC THENL
    [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let HT_SQ_BRANCH = prove
 (`!s t u stack ctx base cap. ht_at_branch s t /\ ht_sq_frame stack ctx base cap t u ==>
       ht_sq_effect stack ctx base cap s u`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP HT_SQ_EFFECT)) THEN
  REWRITE_TAC[ht_at_branch;ht_sq_effect;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_SQ_OFFSET = prove
 (`!k. k = 83 \/ k = 84 ==> word k:int64 = word 83 \/ word k:int64 = word 84`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SQ_SKIP = prove
 (`!k. k < 256 /\ ~(k = 83 \/ k = 84) ==> ~(word k:int64 = word 83 \/ word k:int64 = word 84)`,
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 18446744073709551616`]);;

let ht_sq_route_spec =
 `!bs a tbl tys tms db ns k wait pc stack ctx ra base cap.
    (k = 83 \/ k = 84) /\ LENGTH bs < 2 EXP 64 - 1 /\
    (LENGTH tys) < 2 EXP 64 /\ (LENGTH tms) < 2 EXP 64 /\ (LENGTH db) < 2 EXP 64 /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 104),104))
       [(word pc,LENGTH ht_sub_mc);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (base,8*cap))
       [(word pc,LENGTH ht_sub_mc);(a,LENGTH bs);(tbl,512);(word_sub stack (word 104),112)] /\
    ALL (nonoverlapping (ctx,312))
       [(word pc,LENGTH ht_sub_mc);(base,8*cap);(word_sub stack (word 104),112)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_sub_mc /\ read RIP s = word pc /\
           read RSP s = stack /\ read RBX s = ctx /\ read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word k /\
           read (memory :> bytes64 (word_add ctx (word 104))) s = word (LENGTH tys) /\
           read (memory :> bytes64 (word_add ctx (word 128))) s = word (LENGTH tms) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word (LENGTH db) /\
           read (memory :> bytes64 (word_add ctx (word 288))) s = base /\
           read (memory :> bytes64 (word_add ctx (word 296))) s = word cap /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ wait = word 0 /\
            ?x ps r. ht_queued ctx k x 0 s /\ ht_saved_rule tys tms (LENGTH db) k x 0 ps r /\
              ht_advance (CONS k (MAP val bs)) (tys,tms,db,ns,NONE) =
                SOME(tys,tms,db,ns,SOME r) /\
              2 * LENGTH ps <= cap /\
              read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
              ht_arena base (REVERSE (MAP word (ht_pair_ids ps))) s))
      (ht_sq_effect stack ctx base cap)`;;

let HT_SQ_ROUTE = prove
 (ht_sq_route_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (LABEL_TAC "offset" o MATCH_MP HT_SQ_OFFSET o CONJUNCT1) THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;
    `LENGTH(tys:type list)`;`LENGTH(tms:term list)`;`LENGTH(db:(term list#term)list)`;
    `k:num`;`wait:int64`;`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`base:int64`;`cap:num`] HT_SUB_QUEUE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(LABEL_TAC "body") THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word k:int64`;`pc:num`] HT_SUB) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[ASSUME `word k:int64 = word 83 \/ word k:int64 = word 84`]) (LABEL_TAC "at" o MATCH_MP HT_AT_BRANCH)) THEN
  USE_THEN "body" (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL
   [USE_THEN "at" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;bytes_loaded;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "status") ASSUME_TAC) THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_SQ_BRANCH THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "status" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`;`ps:(num#num)list`] THEN
  MP_TAC(SPECL [`tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
     `k:num`;`MAP val (bs:byte list)`;`x:num`;`0`;`ps:(num#num)list`] HT_QUEUE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
