(* The fixed-arity branch changes only the pending fields and its own
   scratch. Each success witnesses an actual ht_advance step. *)
needs "../outer-proof/queue.ml";;

let ht_queue_effect = new_definition
 `ht_queue_effect stack ctx s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected [(word_sub stack (word 64),64);(word_add ctx (word 152),24)] s t`;;

let HT_QUEUE_EFFECT = prove
 (`!stack ctx s t. ht_queue_frame stack ctx s t ==> ht_queue_effect stack ctx s t`,
  REWRITE_TAC[ht_queue_frame;ht_queue_effect] THEN
  REPEAT GEN_TAC THEN
  REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN CONJ_TAC THENL
    [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let HT_QUEUE_BRANCH = prove
 (`!s t u stack ctx. ht_at_branch s t /\ ht_queue_frame stack ctx t u ==>
       ht_queue_effect stack ctx s u`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP HT_QUEUE_EFFECT)) THEN
  REWRITE_TAC[ht_at_branch;ht_queue_effect;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_FIXED_OFFSET = prove
 (`!k unary. ht_fixed_tag k unary ==>
    ht_fixed_offset (word k) = (if unary then 53 else 87)`,
  GEN_TAC THEN MATCH_MP_TAC bool_INDUCT THEN REWRITE_TAC[ht_fixed_tag] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_fixed_offset] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let HT_FIXED_HANDLERS = prove
 (mk_forall(`unary:bool`,ht_queue_spec `unary:bool`),
  MATCH_MP_TAC bool_INDUCT THEN CONJ_TAC THEN
  (ACCEPT_TAC HT_FIXED_UNARY ORELSE ACCEPT_TAC HT_FIXED_BINARY));;

let ht_queue_route_spec =
 `!bs a tbl tys tms db ns k unary wait pc stack ctx ra.
    ht_fixed_tag k unary /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 64),64))
       [(word pc,LENGTH ht_fixed_mc); (a,LENGTH bs); (tbl,512)] /\
    ALL (nonoverlapping (ctx,184)) [(word pc,LENGTH ht_fixed_mc);(word_sub stack (word 64),72)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fixed_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word k /\
           read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ wait = word 0 /\
            ?x y r. ht_queued ctx k x y s /\
              ht_saved_rule tys tms (LENGTH db) k x y [] r /\
              ht_advance (CONS k (MAP val bs)) (tys,tms,db,ns,NONE) =
                SOME(tys,tms,db,ns,SOME r)))
      (ht_queue_effect stack ctx)`;;

let HT_QUEUE_ROUTE = prove
 (ht_queue_route_spec,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (LABEL_TAC "offset" o MATCH_MP HT_FIXED_OFFSET o CONJUNCT1) THEN
  MP_TAC(SPECL [`unary:bool`;`bs:byte list`;`a:int64`;`tbl:int64`;
    `LENGTH(tys:type list)`;`LENGTH(tms:term list)`;`LENGTH(db:(term list#term)list)`;
    `k:num`;`wait:int64`;`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`] HT_FIXED_HANDLERS) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(LABEL_TAC "body") THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word k:int64`;`pc:num`] HT_FIXED) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[]) (LABEL_TAC "at" o MATCH_MP HT_AT_BRANCH)) THEN
  USE_THEN "body" (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL
   [USE_THEN "at" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;bytes_loaded;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "status") ASSUME_TAC) THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_QUEUE_BRANCH THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "status" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`;`y:num`] THEN
  MP_TAC(SPECL [`tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
     `k:num`;`MAP val (bs:byte list)`;`x:num`;`y:num`;`[]:(num#num)list`] HT_QUEUE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
