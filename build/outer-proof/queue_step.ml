(* Meet the streaming transition contract for the eight fixed instructions. *)
needs "../outer-proof/queue_keep.ml";;

let ht_queue_stable = new_definition
 `ht_queue_stable ctx stack aux keep <=>
    !s t. ht_queue_effect (word_sub stack (word 8)) ctx s t ==>
       (keep s ==> keep t) /\
       (!st bs c xs rest st' a unary. ht_fixed_tag (val c) unary /\
          ht_take_record bs = SOME(c,xs,rest) /\
          ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
          aux (a:int64,bs,st) ([]:(num#num)list) s ==>
          aux (word_add a (word(2 + LENGTH xs)),rest,st') [] t)`;;

let HT_QUEUE_SETUP = prove
 (`!layout pc stack classes a bs c xs rest.
    ht_queue_place layout pc stack classes /\ ht_cursor layout stack a bs /\
    ht_take_record bs = SOME(c,xs,rest) ==>
    LENGTH xs < 2 EXP 64 - 1 /\
    ALL (nonoverlapping (word_sub (word_sub stack (word 8)) (word 64),64))
       [(word(pc+4904),LENGTH ht_fixed_mc); (word_add a (word 1),LENGTH xs); (classes,512)] /\
    ALL (nonoverlapping (FST layout,184))
       [(word(pc+4904),LENGTH ht_fixed_mc);(word_sub (word_sub stack (word 8)) (word 64),72)]`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP HT_CURSOR_RECORD)) THEN
  REWRITE_TAC[ht_cursor;ht_queue_place;ht_place;ht_scratch;ALLPAIRS;ALL] THEN
  REPEAT STRIP_TAC THEN ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC));;

let HT_QUEUE_SAME = prove
 (`!layout pc stack classes s t. ht_queue_place layout pc stack classes /\
    ht_queue_effect (word_sub stack (word 8)) (FST layout) s t ==>
    ht_protected (ht_qwrites stack (FST layout)) s t /\
    nonoverlapping (FST layout,184) (word_sub stack (word 224),256) /\
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s`,
  REWRITE_TAC[ht_queue_place;ht_queue_effect;ht_qwrites;ALL] THEN MESON_TAC[]);;

let HT_QUEUE_RESUME = prove
 (`!layout pc stack classes bs a c xs rest areas aux keep st s t.
    ht_queue_place layout pc stack classes /\
    ht_queue_stable (FST layout) stack aux keep /\
    ht_take_record bs = SOME(c,xs,rest) /\
    ht_tail_call (word_add a (word 1)) xs (val c) pc stack (FST layout) 54 s /\
    ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\
    ht_ready pc stack layout classes (ht_queue_aux layout pc areas aux) keep a bs st s /\
    ht_queue_effect (word_sub stack (word 8)) (FST layout) s t /\
    read RIP t = word(pc+54) /\ read RSP t = stack ==>
    ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack (FST layout) (read RAX t) t /\
    keep t /\ ht_static pc classes t /\ bytes_loaded t (word(pc+4904)) ht_fixed_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) t = classes /\
    ht_decls layout (FST st) (FST(SND st)) t /\
    ht_cursor layout stack (word_add a (word(2 + LENGTH xs))) rest /\
    ht_room_for (FST layout) areas (word_add a (word(2 + LENGTH xs))) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_READY_PARTS;ht_queue_aux;ht_tail_call;ht_tail_span] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_QUEUE_SAME (CONJ th h)))) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_CURSOR_RECORD (CONJ th h)))) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    ASSUME_TAC (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN
  SUBGOAL_THEN `ht_static pc classes t /\ bytes_loaded t (word(pc+4904)) ht_fixed_mc`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_QUEUE_KEEP_STATIC THEN
    MAP_EVERY EXISTS_TAC [mk_var("layout",type_of ht_layout_tm);`stack:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_static] o
    check (fun th -> concl th = `ht_static pc classes t`)) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_QUEUE_KEEP_SPAN THEN
    MAP_EVERY EXISTS_TAC [mk_var("layout",type_of ht_layout_tm);`stack:int64`;
       `areas:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ht_queue_stable];
    ASM_MESON_TAC[HT_QUEUE_KEEP_POINTER];
    ASM_MESON_TAC[HT_QUEUE_KEEP_DECLS]]);;

let ht_queue_step_spec =
 `!pc stack layout classes areas aux keep.
    ht_queue_place layout pc stack classes /\ ht_queue_stable (FST layout) stack aux keep ==>
    !st bs a c xs rest unary.
      ht_fixed_tag (val c) unary /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_tail_call (word_add a (word 1)) xs (val c) pc stack (FST layout) 54 s /\
            ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\
            ht_ready pc stack layout classes (ht_queue_aux layout pc areas aux) keep a bs st s)
       (\t. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack (FST layout) (read RAX t) t /\
            keep t /\ (read RAX t = word 0 \/
              ?st'. ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
                ht_ready pc stack layout classes (ht_queue_aux layout pc areas aux) keep
                  (word_add a (word(2 + LENGTH xs))) rest st' t))`;;

let HT_QUEUE_STEP = prove
 (ht_queue_step_spec,
  let lay = mk_var("layout",type_of ht_layout_tm) in
  let ctx = mk_icomb(`FST:A#B->A`,lay) in
  let wait = vsubst [ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s` in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place") (LABEL_TAC "stable")) THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`tys:type list`;`tms:term list`;`db:(term list#term)list`;
                       `ns:(num list)list`;`pending:ht_rule option`;
                       `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`;`unary:bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tag") (LABEL_TAC "take")) THEN
  X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "call")
    (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ready"))) THEN
  USE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ready;ht_queue_aux]) THEN
  USE_THEN "place" (fun p -> USE_THEN "take" (fun tk -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC (MATCH_MP HT_QUEUE_SETUP (CONJ p (CONJ h tk)))))) THEN
  USE_THEN "place" (fun p -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TERM_COUNT (CONJ (CONJUNCT1(REWRITE_RULE[ht_queue_place] p)) h)))) THEN
  FIRST_ASSUM (fun h ->
    let th = CONV_RULE(REWR_CONV(SPEC_ALL ht_stash)) h in
    MAP_EVERY ASSUME_TAC [CONJUNCT1 th;CONJUNCT1(CONJUNCT2 th)]) THEN
  USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tail_call]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_static))) THEN
  MP_TAC(SPECL [`xs:byte list`;`word_add a (word 1):int64`;`classes:int64`;
    `tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
    `val(c:byte)`;`unary:bool`;wait;`pc+4904`;`word_sub stack (word 8):int64`;
    ctx;`word(pc+54):int64`] HT_QUEUE_ROUTE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "rip")
     (CONJUNCTS_THEN2 (LABEL_TAC "rsp") (LABEL_TAC "status"))) (LABEL_TAC "frame")) THEN
  W(fun (asl,_) ->
    STRIP_ASSUME_TAC (REWRITE_RULE[FST;SND] (MATCH_MP HT_QUEUE_RESUME (end_itlist CONJ
      (map (fun n -> assoc n asl)
        ["place";"stable";"take";"call";"span";"ready";"frame";"rip";"rsp"]))))) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN EXISTS_TAC `(tys:type list,tms:term list,db:(term list#term)list,
                               ns:(num list)list,SOME (r:ht_rule))` THEN
  MP_TAC(SPECL [ctx;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
      `ns:(num list)list`;`pending:ht_rule option`;`ps:(num#num)list`;`s:x86state`;
      `t:x86state`;`word_sub stack (word 8):int64`;`val(c:byte)`;`unary:bool`;
      `x:num`;`y:num`;`r:ht_rule`;`MAP val (xs:byte list)`] HT_QUEUE_STASH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ht_ready;ht_queue_aux] THEN
  EXISTS_TAC `[]:(num#num)list` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "stable" (fun th -> USE_THEN "frame" (fun h ->
    MATCH_MP_TAC(CONJUNCT2(MATCH_MP (REWRITE_RULE[ht_queue_stable] th) h)))) THEN
  MAP_EVERY EXISTS_TAC [`(tys:type list,tms:term list,db:(term list#term)list,
                         ns:(num list)list,pending:ht_rule option)`;
                       `bs:byte list`;`c:byte`;`unary:bool`] THEN ASM_REWRITE_TAC[]);;
