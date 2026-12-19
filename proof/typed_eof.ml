(* The anchor gate is first. Only the zero-remaining path enters
   the definition gate, which separately tests both context words. *)
needs "../../proof/anchor_route.ml";;
needs "../../proof/typed_entry.ml";;
needs "../../proof/outer_eof.ml";;
needs "../outer-proof/specified_code.ml";;

let HT_TD_END_JOIN = prove
 (`!s t u. ht_sm_return_frame s t /\ ht_sm_return_frame t u ==> ht_sm_return_frame s u`,
  SUBGOAL_THEN `ht_sm_return_frame ,, ht_sm_return_frame = ht_sm_return_frame` MP_TAC THENL
   [REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[seq;FUN_EQ_THM] THEN MESON_TAC[]]);;

let HT_TD_END_OFFSET = prove
 (`!pc. word_sub (word(pc+25720)) (word 10535):int64 = word(pc+15185)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_td_guards_spec =
 `!a pc stack ctx fresh count left.
    ensures x86
     (\s. ht_td_call a [] 0 pc stack ctx 77 s /\
          bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = count /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left)
     (\s. (read RIP s = word(pc+77) /\ read RSP s = stack /\ read RAX s = word 0) \/
          (read RIP s = word(pc+229) /\ read RSP s = word_sub stack (word 8) /\
           fresh = word 0 /\ count = word 0 /\ left = word 0))
     ht_sm_return_frame`;;

let HT_TD_GUARDS = prove
 (ht_td_guards_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_td_call] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let fields = [`ctx:int64`;`word_sub stack (word 8):int64`;`word(pc+77):int64`] in
  let back = WORD_RULE `word_add (word_sub x y) y:int64 = x` in
  HT_CHAIN_TAC(REWRITE_RULE[back;HT_TD_END_OFFSET]
    (SPECL (`pc+25720`::fields@[`left:int64`]) HT_AN_EOF)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME)) THEN
  HT_CHAIN_TAC(REWRITE_RULE[back;HT_OG_FINISH_OFFSET]
    (SPECL (`pc+15185`::fields@[`fresh:int64`;`count:int64`]) HT_OG_END)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_END_JOIN THEN EXISTS_TAC `t:x86state` THEN
    ASM_REWRITE_TAC[]);;

let ht_td_pending = new_recursive_definition ht_request_RECURSION
 `(ht_td_pending HIdle = NONE) /\
  (ht_td_pending (HIntroduce d p) = NONE) /\
  (ht_td_pending (HOrdinary r) = SOME r) /\
  (ht_td_pending (HPostulate p) = NONE)`;;

let HT_TD_IDLE = prove
 (`!ctx ds req s.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_tg_status ctx ds req s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
    ht_td_pending req = NONE ==> req = HIdle`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_TG_STATUS) THEN ASM_REWRITE_TAC[VAL_WORD_0;ARITH] THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_tg_status]) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC WORD_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[ht_td_pending;option_DISTINCT]);;

let HT_TD_LAST = prove
 (`!ctx ds req s ws tys tms db labels r.
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_tg_status ctx ds req s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
    ht_task_anchors job ds ws /\ LENGTH ws < 2 EXP 64 /\ word(LENGTH ws):int64 = word 0 /\
    ht_drive_verdict ([],(ht_task_goal job)) (ht_finish_state (tys,tms,db,labels,ht_td_pending req)) r
    ==> ht_td_verdict (ht_td_target job) (ht_full_finish (ds,tys,tms,db,labels,req)) r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_drive_verdict;ht_finish_state] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;ht_td_verdict] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  SUBGOAL_THEN `ws:(num list)list = []` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `word(LENGTH(ws:(num list)list)):int64 = word 0` THEN
    ASM_SIMP_TAC[GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT;LENGTH_EQ_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `req = HIdle` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TD_IDLE THEN MAP_EVERY EXISTS_TAC [`ctx:int64`;`ds:ht_entry list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_full_finish;ht_bind;option_INJ;UNWIND_THM1;ht_td_target]);;

let ht_td_eof_inputs = new_definition
 `ht_td_eof_inputs job pc ctx ds req ws s <=>
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read (memory :> bytes64 (word_add ctx (word 504))) s = word(LENGTH ws) /\
    ht_tg_status ctx ds req s /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\
    ht_task_anchors job ds ws /\ LENGTH ws < 2 EXP 64`;;

let ht_td_eof_handler_spec =
 `!pc stack ctx run keep a ds tys tms db labels req ws.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_export_contract T pc stack ctx run keep ([],(ht_task_goal job)) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\ ht_drive_region a [] pc stack ==>
    hoare x86
     (\s. ht_td_call a [] 0 pc stack ctx 77 s /\
          ht_td_eof_inputs job pc ctx ds req ws s /\
          run a [] (tys,tms,db,labels,ht_td_pending req) s)
     (\s. bytes_loaded s (word pc) ht_typeddrive_mc /\ read RIP s = word(pc+77) /\
          read RSP s = stack /\ keep s /\
          ht_td_verdict (ht_td_target job) (ht_full_finish (ds,tys,tms,db,labels,req)) (read RAX s))`;;

let HT_TD_EOF_HANDLER = prove
 (ht_td_eof_handler_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_export_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "code")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "keep")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame") (CONJUNCTS_THEN2 (LABEL_TAC "eof") (K ALL_TAC))))
    (CONJUNCTS_THEN2 (LABEL_TAC "live") (LABEL_TAC "space")))) THEN
  REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_eof_inputs]) THEN
  let fields = [`a:int64`;`pc:num`;`stack:int64`;`ctx:int64`;
    `read (memory :> bytes64 (word_add ctx (word 392))) s`;
    `read (memory :> bytes64 (word_add ctx (word 384))) s`;
    `word(LENGTH(ws:(num list)list)):int64`] in
  HT_CHAIN_TAC(SPECL fields HT_TD_GUARDS) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out")
   (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME))) THEN
  USE_THEN "frame" (fun f -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP f)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_call]) THEN
  SUBGOAL_THEN `(run:int64->byte list->type list#term list#(term list#term)list#
      (num list)list#ht_rule option->x86state->bool) a [] (tys,tms,db,labels,ht_td_pending req) t`
    ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    SUBGOAL_THEN `(keep:x86state->bool) t` ASSUME_TAC THENL
     [USE_THEN "keep" (fun h -> FIRST_ASSUM (ACCEPT_TAC o MATCH_MP h));ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_td_verdict;bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  USE_THEN "eof" (fun h -> MP_TAC(SPECL
    [`(tys:type list,tms:term list,db:(term list#term)list,labels:(num list)list,ht_td_pending req)`;
     `a:int64`] h)) THEN
  ANTS_TAC THENL
   [USE_THEN "live" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_full_live]) THEN
    ASM_REWRITE_TAC[ht_policy_live;ht_term_live];DISCH_THEN HT_CALL_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_drive_call;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  USE_THEN "code" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h])) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_LAST THEN
  MAP_EVERY EXISTS_TAC [`ctx:int64`;`s:x86state`;`ws:(num list)list`] THEN ASM_REWRITE_TAC[]);;

let ht_td_run = new_definition
 `ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws =
    ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap
          lb lc lh ids (ht_ev_extra (ht_sg_goal (FST layout) ptr ws) (ht_drive_saved stack ra b x y)))`;;

let HT_TD_RUN_CONTRACT = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term (ht_task_goal job) ==>
    ht_export_contract T pc (word_sub stack (word 24)) (FST layout)
      (ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws)
      (ht_drive_saved stack ra b x y) ([],(ht_task_goal job))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_run] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_SG_CONTRACT THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
  ASM_REWRITE_TAC[HT_SG_EQUIPPED]);;

let HT_TD_EOF_SITE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u ds tys tms db labels req left.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term (ht_task_goal job) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_drive_region u [] pc (word_sub stack (word 24)) ==>
    hoare x86
     (\s. ht_td_call u [] 0 pc (word_sub stack (word 24)) (FST layout) 77 s /\
          ht_td_eof_inputs job pc (FST layout) ds req left s /\
          ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
             ra b x y ptr ws u [] (tys,tms,db,labels,ht_td_pending req) s)
     (\s. bytes_loaded s (word pc) ht_typeddrive_mc /\ read RIP s = word(pc+77) /\
          read RSP s = word_sub stack (word 24) /\ ht_drive_saved stack ra b x y s /\
          ht_td_verdict (ht_td_target job) (ht_full_finish (ds,tys,tms,db,labels,req)) (read RAX s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_TD_EOF_HANDLER THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV ETA_CONV) THEN MATCH_MP_TAC HT_TD_RUN_CONTRACT THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[]);;
