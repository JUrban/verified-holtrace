(* The S/T branch is a streaming state transition, including the
   actual decoded operand slots required by the later claim. *)
needs "../outer-proof/inst_frame.ml";;

let ht_sq_step_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep.
    ht_sq_place pool layout pc stack classes base cap cells ends room limit code /\
    (!s t. ht_protected (ht_sq_writes (word_sub stack (word 8)) (FST layout) base cap) s t ==>
           keep s ==> keep t) ==>
    !st bs a c xs rest.
      (val c = 83 \/ val c = 84) /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_claim_call (word_add a (word 1)) xs (val c) pc stack (FST layout) 54 s /\
            ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\
            ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep a bs st s)
       (\t. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack (FST layout) (read RAX t) t /\
            keep t /\ (read RAX t = word 0 \/
              ?st'. ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
                ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep
                  (word_add a (word(2 + LENGTH xs))) rest st' t))`;;

let HT_SQ_STEP = prove
 (ht_sq_step_spec,
  let lay = mk_var("layout",type_of ht_layout_tm) in
  let ctx = mk_icomb(`FST:A#B->A`,lay) in
  let wait = vsubst [ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s` in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place") (LABEL_TAC "stable")) THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
                       `ns:(num list)list`;`pending:ht_rule option`;
                       `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") (LABEL_TAC "take")) THEN
  X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "call")
    (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ready"))) THEN
  USE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_i_state;ht_ready;ht_queue_aux;
      ht_link_aux;ht_i_aux;ht_i_hold;ht_i_pairs;FST;SND]) THEN
  USE_THEN "take" (fun tk -> FIRST_ASSUM(fun h -> FIRST_ASSUM(fun j ->
    STRIP_ASSUME_TAC(MATCH_MP HT_SQ_INPUT (CONJ h (CONJ j tk)))))) THEN
  USE_THEN "place" (fun p -> FIRST_ASSUM (fun h ->
    let ph = CONJ (CONJUNCT1(REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF] p)) h in
    STRIP_ASSUME_TAC(MATCH_MP HT_I_TYPE_COUNT ph) THEN STRIP_ASSUME_TAC(MATCH_MP HT_TERM_COUNT ph))) THEN
  FIRST_ASSUM (fun h ->
    let th = CONV_RULE(REWR_CONV(SPEC_ALL ht_stash)) h in
    MAP_EVERY ASSUME_TAC [CONJUNCT1 th;CONJUNCT1(CONJUNCT2 th)]) THEN
  USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_call]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_static))) THEN
  MP_TAC(SPECL [`xs:byte list`;`word_add a (word 1):int64`;`classes:int64`;
    `tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
    `val(c:byte)`;wait;`pc+5422`;`word_sub stack (word 8):int64`;
    ctx;`word(pc+54):int64`;`base:int64`;`cap:num`] HT_SQ_ROUTE) THEN
  ANTS_TAC THENL
   [USE_THEN "place" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sq_place;LET_DEF;LET_END_DEF;ALL]) THEN
    ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "rip")
     (CONJUNCTS_THEN2 (LABEL_TAC "rsp") (LABEL_TAC "status"))) (LABEL_TAC "frame")) THEN
  MP_TAC(SPECL [`pool:int64#num#int64#int64#int64#int64#int64#num`;
    mk_var("layout",type_of ht_layout_tm);`pc:num`;`stack:int64`;`classes:int64`;
    `base:int64`;`cap:num`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`code:byte list`;
    `s:x86state`;`t:x86state`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`a:int64`;`bs:byte list`;
    `word_add a (word(2 + LENGTH(xs:byte list))):int64`;`rest:byte list`] HT_SQ_PRESERVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_i_fixed];ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_i_fixed;ht_tail_span]) THEN
  USE_THEN "frame" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sq_effect]) THEN
  SUBGOAL_THEN `keep (t:x86state):bool` ASSUME_TAC THENL
   [USE_THEN "stable" (fun th -> FIRST_ASSUM(fun h -> MATCH_MP_TAC(MATCH_MP th h))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_static] o
    check (fun th -> concl th = `ht_static pc classes t`)) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN EXISTS_TAC `(tys:type list,tms:term list,db:(term list#term)list,
                               ns:(num list)list,SOME (r:ht_rule))` THEN
  MP_TAC(SPECL [ctx;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
      `ns:(num list)list`;`pending:ht_rule option`;`ps:(num#num)list`;`s:x86state`;
      `t:x86state`;`val(c:byte)`;`x:num`;`r:ht_rule`;`MAP val (xs:byte list)`;
      `ps':(num#num)list`] HT_SQ_STASH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[ht_i_state;ht_ready;ht_queue_aux] THEN
  EXISTS_TAC `ps':(num#num)list` THEN
  ASM_REWRITE_TAC[ht_link_aux;ht_i_aux;ht_i_hold;ht_i_pairs;FST;SND] THEN
  FIRST_ASSUM(fun th -> let th' = CONV_RULE(REWR_CONV(SPEC_ALL ht_proof_aux)) th in
    if not (vfree_in `t:x86state` (concl th')) then failwith "after" else
    REWRITE_TAC[ht_proof_aux;th']));;
