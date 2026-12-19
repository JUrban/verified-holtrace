(* The shared gate only writes the last tag and pending code. On a
   forwarded record the handler sees the same dictionaries, archive,
   current arguments, return addresses and remaining input. *)
needs "../../proof/typed_forward.ml";;

let ht_td_pick_space = new_definition
 `ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let ctx = FST layout in
    let writes = ht_outer_changes ctx in
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let ht_td_chosen = new_definition
 `ht_td_chosen pc stack ctx u c xs more watch ds req fresh s <=>
    read RIP s = ht_outer_select (pc+15185) (val c) (~(fresh = word 0)) /\
    read RSP s = ht_td_sp watch stack /\
    read (memory :> bytes64 (ht_td_sp watch stack)) s = ht_td_ra watch pc /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word(val(c:byte)) /\
    read RDI s = word_add u (word 1) /\ read RSI s = word(LENGTH xs) /\
    ht_input s (word_add u (word 1)) xs /\
    read R12 s = word_add u (word(2 + LENGTH xs)) /\ read R13 s = word(LENGTH more) /\
    ht_input s (word_add u (word(2 + LENGTH xs))) more /\
    (watch <=> ht_an_watch (word(val c)) fresh
        (read (memory :> bytes64 (word_add ctx (word 504))) s)) /\
    read (memory :> bytes64 (word_add ctx (word 400))) s = word(val c) /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = ht_td_flag (val c) fresh /\
    ht_td_forward (val c) fresh /\
    (ht_td_law req <=> 1 < val fresh) /\
    (ht_full_replaceable req <=> val fresh <= 1 /\
       read (memory :> bytes64 (word_add ctx (word 152))) s = word 0) /\
    (ht_td_flag (val c) fresh = fresh ==> ht_tg_status ctx ds req s)`;;

let HT_TD_CHOSEN = prove
 (`!pc stack ctx a bs u input c xs more watch ds req fresh s t.
    ht_td_space stack ctx pc /\ ht_td_exit_clear a bs pc stack (ht_outer_changes ctx) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_landing pc (word_sub stack (word 24)) ctx u c xs more watch s /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_tg_status ctx ds req s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
    ht_td_forward (val c) fresh /\
    read RIP t = ht_outer_select (pc+15185) (val c) (~(fresh = word 0)) /\
    read RSP t = ht_td_sp watch (word_sub stack (word 24)) /\
    read (memory :> bytes64 (word_add ctx (word 400))) t = word(val c) /\
    read (memory :> bytes64 (word_add ctx (word 392))) t = ht_td_flag (val c) fresh /\
    ht_td_forward_frame ctx s t ==>
    ht_td_chosen pc (word_sub stack (word 24)) ctx u c xs more watch ds req fresh t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_space;ht_td_exit_clear;ht_td_landing;
    ht_td_forward_frame;ht_claim_regs] THEN STRIP_TAC THEN
  let w = `ht_outer_changes ctx` and s = `s:x86state` and t = `t:x86state` in
  MAP_EVERY (fun q -> MP_TAC(SPECL [q;w;s;t] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ht_outer_changes;ALL;ht_td_sp] THEN
      TRY COND_CASES_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
    [`word_add ctx (word 152):int64`;`word_add ctx (word 504):int64`;
     `word_sub (word_sub stack (word 24)) (word 8):int64`;
     `ht_td_sp watch (word_sub stack (word 24))`] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_LAW) THEN
  MP_TAC(SPEC_ALL HT_TG_STATUS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM ((fun h -> UNDISCH_THEN (concl h) (ASSUME_TAC o SYM o REWRITE_RULE
    [ASSUME `read (memory :> bytes64 (word_add ctx (word 392))) s = fresh`]) THEN ALL_TAC)
    o check (fun h -> is_eq(concl h) && lhs(concl h) = `watch:bool`)) THEN
  REWRITE_TAC[ht_td_chosen] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TD_ARGS_CLEAR THEN MAP_EVERY EXISTS_TAC
      [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC
      [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_tg_status]) THEN
    REWRITE_TAC[ht_tg_status;ht_dr_pending] THEN ASM_REWRITE_TAC[]]);;

let ht_td_selected = new_definition
 `ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh s <=>
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    LENGTH xs < 2 EXP 64 - 1 /\ LENGTH more < 2 EXP 64 /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_drive_saved stack ra b x y s /\ bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_td_chosen pc (word_sub stack (word 24)) (FST layout) u c xs more watch ds req fresh s`;;

let ht_td_pick_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_space stack (FST layout) pc /\
    ~(val c = 65) /\ ~(val c = 68) /\ ~(val c = 98) /\ ~(val c = 99) /\
    (val c = 116 ==> ~ht_td_law req) /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s /\
    (!fresh t. ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh t ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) t)
    ==> eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_PICK = prove
 (ht_td_pick_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_pick_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_exit_clear]) THEN
  SUBGOAL_THEN `~(val(c:byte) = 0) /\ val c < 256 /\ LENGTH(more:byte list) < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_arrived]) THEN
    FIRST_ASSUM (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_drive_region]) THEN
    UNDISCH_TAC `ht_take_record input = SOME(c,xs,more)` THEN
    REWRITE_TAC[HT_TAKE_RECORD;HT_TAKE_LINE;ALL;MAP;ht_print] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let fresh = ht_td_fetch 392 and w = mk_comb(`ht_outer_changes`,ht_at_ctx) in
  let sp = `ht_td_sp watch (word_sub stack (word 24))` in
  MP_TAC(SPECL [`pc:num`;sp;`ht_td_ra watch pc`;ht_at_ctx;`val(c:byte)`;fresh] HT_TD_FORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
       ASSUME_TAC(CONJUNCT1(MATCH_MP HT_TG_STATUS (CONJ h k))))) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_LAW) THEN
    FIRST_X_ASSUM (MP_TAC o C MATCH_MP (ASSUME `val(c:byte) = 116`)) THEN
    ASM_REWRITE_TAC[NOT_LT];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_landing]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_td_forward_frame] h))) THEN
  ASM_CASES_TAC (list_mk_comb(`ht_td_forward`,[`val(c:byte)`;fresh])) THENL
   [FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME (list_mk_comb(`ht_td_forward`,[`val(c:byte)`;fresh]))]
      o check (is_cond o concl));
    SUBGOAL_THEN `~watch` ASSUME_TAC THENL
     [FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ht_td_forward]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[ht_td_ra;ht_td_sp;WORD_RULE `word_add (word_sub x y) y = x`] THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_TD_REJECT THEN
    REWRITE_TAC[ht_td_failed;GSYM (ASSUME `ht_drive_mc = ht_typeddrive_mc`)] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ALL_TAC;ALL_TAC;MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_drive_mc = ht_typeddrive_mc`]) THEN
    ASM_REWRITE_TAC[fst HT_OG_EXEC]] THEN
  FIRST_ASSUM (fun h -> MATCH_MP_TAC (SPECL [fresh;`t:x86state`] h)) THEN
  REWRITE_TAC[ht_td_selected] THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THENL
   [MATCH_MP_TAC HT_TD_RUN_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;w] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_EXTRA_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;w] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_TD_CHOSEN THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN
  UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC]);;

let ht_td_chosen_back_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more watch s t ds req fresh.
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_chosen pc (word_sub stack (word 24)) ctx u c xs more watch ds req fresh s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_returned pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc`;;

let HT_TD_CHOSEN_BACK = prove (ht_td_chosen_back_spec,ht_td_back_tac ht_td_chosen);;

let ht_td_chosen_back_args writes =
  ht_td_back_args writes @ [`ds:ht_entry list`;`req:ht_request`;`fresh:int64`];;
