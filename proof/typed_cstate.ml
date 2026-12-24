(* The c preflight changes the last tag and uses bounded stack space.
   Its three continuations share one preserved state. *)
needs "../../proof/typed_center.ml";;

let ht_tc_cursor = new_definition
 `ht_tc_cursor pc stack ctx u xs more s <=>
    read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ ht_input s (word_add u (word 1)) xs /\
    read R12 s = word_add u (word(2 + LENGTH xs)) /\ read R13 s = word(LENGTH more) /\
    ht_input s (word_add u (word(2 + LENGTH xs))) more`;;

let ht_td_cstate = new_definition
 `ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) s <=>
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    LENGTH xs < 2 EXP 64 - 1 /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_drive_saved stack ra b x y s /\ bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_tg_status (FST layout) ds req s /\
    ht_tc_cursor pc (word_sub stack (word 24)) (FST layout) u xs more s`;;

let ht_td_cspace = new_definition
 `ht_td_cspace a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes <=>
    let ctx = FST layout in
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 152),8)) writes /\
    ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes`;;

let ht_td_cstate_args = ht_td_args @ ht_td_row @ [ht_td_st];;
let ht_td_cargs = ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st;;
let ht_td_cstate_keep_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req s t writes.
    ht_td_cspace a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) s /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) t`;;

let HT_TD_CSTATE_KEEP = prove
 (ht_td_cstate_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_cspace;LET_DEF;LET_END_DEF;ht_td_cstate;
    ht_tc_cursor;ht_claim_regs] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_exit_clear]) THEN
  let ws = `writes:(int64#num)list` and s = `s:x86state` in
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THENL
   [MATCH_MP_TAC HT_TD_RUN_KEEP THEN MAP_EVERY EXISTS_TAC [s;ws] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_EXTRA_KEEP THEN MAP_EVERY EXISTS_TAC [s;ws] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_TD_STATUS_KEEP THEN MAP_EVERY EXISTS_TAC [s;ws] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TD_ARGS_CLEAR THEN MAP_EVERY EXISTS_TAC
      [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC
      [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [ws;s] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC]);;

let ht_td_ctag_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    val c = 99 /\
    nonoverlapping (word(pc+15185),3928) (word_add (FST layout) (word 400),8) /\
    ht_td_cspace a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors [(word_add (FST layout) (word 400),8)] /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s /\
    (!t. ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) t /\
       read (memory :> bytes64 (word_add (FST layout) (word 400))) t = word 99 /\
       (read RIP t = word((pc+15185)+126) \/ read RIP t = word((pc+15185)+3812)) /\
       read RSP t = word_sub (word_sub stack (word 24)) (word 8) /\
       read RDI t = word_add u (word 1) /\ read RSI t = word(LENGTH xs) ==>
       eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) t) ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_CTAG = prove
 (ht_td_ctag_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ARITH] o MATCH_MP HT_LATE_SLOW) THEN
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_landing]) THEN
  MP_TAC(SPECL [`pc+15185`;ht_at_ctx;`word(LENGTH(ht_operators ds)):int64`] HT_TC_TAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+15185)+3578=pc+18763`] THEN MATCH_MP_TAC HT_TC_BYTES THEN
    ASM_REWRITE_TAC[ARITH_RULE `(pc+15185)+3578=pc+18763`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
     (STRIP_ASSUME_TAC o MATCH_MP HT_TC_TAG_KEEP)) THEN
  FIRST_X_ASSUM (fun h -> MATCH_MP_TAC (SPEC `t:x86state` h)) THEN
  ASM_REWRITE_TAC[ht_td_sp] THEN
  let w = vsubst [ht_at_ctx,`ctx:int64`] `[(word_add ctx (word 400):int64,8)]` in
  MATCH_MP_TAC(SPECL (ht_td_cargs @ [`s:x86state`;`t:x86state`;w]) HT_TD_CSTATE_KEEP) THEN
  ASM_REWRITE_TAC[ht_td_cstate;ht_tc_cursor;ht_td_ra;ht_td_sp]);;
