(* Finish either qualified reader and publish its result. The ordinary
   route returns through the symbol check. The direct route already has
   its evidence from the bijection matcher. *)
needs "../../proof/typed_cdispatch.ml";;

let ht_td_cback_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more s t.
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_tc_cursor pc (word_sub stack (word 24)) ctx u xs more s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_returned pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc`;;

let HT_TD_CBACK = prove (ht_td_cback_spec,ht_td_back_tac ht_tc_cursor);;

let ht_td_const_space = new_definition
 `ht_td_const_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let deep = word_sub callsp (word 8) in
    let writes = CONS (ht_visit_area callsp,3145728) (ht_writable layout deep) in
    ht_td_croute a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_qplace a bs pc layout callsp classes /\
    ht_outer_qplace a bs pc layout deep classes /\
    ht_oq_space (pc+15185) callsp layout symbols nc /\
    ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 400),8)) writes`;;

let ht_td_cread_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req s.
    val c = 99 /\
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_const_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) s /\
    read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word 99 /\
    (ht_tc_direct (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (word_add u (word 1)) xs ds tys tms s \/
     read RIP s = word((pc+15185)+1328) /\
     read RSP s = word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8) /\
     read R14 s = word 99 /\
     read (memory :> bytes64 (word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8))) s = word((pc+15185)+209) /\
     read RDI s = word_add u (word 1) /\ read RSI s = word(LENGTH xs)) ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_cwrap_tac =
  MATCH_MP_TAC HT_OQ_SPACE THEN MAP_EVERY EXISTS_TAC
    [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];;

let ht_td_ccommit_tac direct w =
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  (if direct then
     FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_wrapper_frame]) THEN
     SUBGOAL_THEN `ht_claim_regs s t` ASSUME_TAC THENL [ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC]
   else ALL_TAC) THEN
  MP_TAC(SPECL (filter ((<>) `watch:bool`) (ht_td_back_args w)) HT_TD_CBACK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT) THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  (if direct then
     FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(MATCH_MP (SPEC `tm:term` h) k)))
   else ALL_TAC) THEN
  MP_TAC(SPECL (striplist dest_pair ht_td_st @ [`MAP val (xs:byte list)`;`tm:term`]) HT_TD_CONSTANT_RECORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN ht_td_term_slot_tac w;;

let HT_TD_CREAD = prove
 (ht_td_cread_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_const_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_decl_space]) THEN
  ht_td_copen_tac THEN ht_td_term_link_tac THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let stack = ht_td_call_sp and ra = `word(pc+54):int64` in
  let deep = `word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8):int64` in
  let w = list_mk_comb(`ht_writable`,[layout;stack])
  and dw = mk_cons (mk_pair(mk_comb(`ht_visit_area`,stack),`3145728`)) (list_mk_comb(`ht_writable`,[layout;deep])) in
  let open_slot writes =
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_slot_space] o
       check (fun h -> is_comb(concl h) && rand(concl h) = writes)) in
  FIRST_X_ASSUM (DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [open_slot w THEN FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tc_direct]) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OQ_BYTES) THEN
    MP_TAC(SPECL ([`word 99:byte`] @ ht_td_types_args @ [layout;`tys:type list`;`tms:term list`;
      `xs:byte list`;`word_add u (word 1):int64`;`classes:int64`;`(pc+15185)+1328`;stack;ra]) HT_OQ_LAYOUT) THEN
    ANTS_TAC THENL [ht_td_cwrap_tac;DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV;ht_td_ccommit_tac true w];
    open_slot dw THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(SPECL ([`pc+15185`;stack;ra;layout;`symbols:int64`;`nc:num`;`pc:num`;ht_td_ret;
       `classes:int64`;`ds:ht_entry list`;`tys:type list`;`tms:term list`] @ ht_td_types_args @
       [`word_add u (word 1):int64`;`xs:byte list`]) HT_TD_INSERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ht_td_cwrap_tac;DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[ht_oq_fixed];ht_td_ccommit_tac false dw]]);;
