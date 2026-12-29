(* The C guard rejects a pending ordinary inference or an exhausted
   manifest. After installation, compare the actual source slot. *)
needs "../../proof/typed_c_enter.ml";;

let HT_TD_C_ABORT = prove
 (`!pc stack ctx state_ok u c xs more st ra b x y s r watch.
    ht_drive_mc = ht_typeddrive_mc /\
    bytes_loaded s (word pc) ht_drive_mc /\ bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_saved stack ra b x y s /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    read RSP s = ht_td_sp watch (word_sub stack (word 24)) /\
    read (memory :> bytes64 (ht_td_sp watch (word_sub stack (word 24)))) s = ht_td_ra watch pc /\
    read (memory :> bytes64 (word_sub (word_sub stack (word 24)) (word 8))) s = word(pc+54) /\
    ht_outer_guard_frame s r /\ read RIP r = word((pc+15185)+737) ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx state_ok
        (ht_drive_saved stack ra b x y) u c xs more st) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_GUARD_FRAME) THEN
  HT_CHAIN_TAC(SPECL [`pc+15185`;ht_td_watched_sp;`ht_td_ra watch pc`] HT_OD_BAD) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TD_BAD THEN EXISTS_TAC `watch:bool` THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME)) THEN
  REWRITE_TAC[ht_td_bad;GSYM (ASSUME `ht_drive_mc = ht_typeddrive_mc`)] THEN
  UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_drive_saved;READ_COMPONENT_COMPOSE]);;

let ht_td_c_handler_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch fresh ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 67 /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_C_HANDLER = prove
 (ht_td_c_handler_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_c_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPEC `watch:bool`) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  let rest = mk_var("rest",type_of ht_nm_pins) in
  FIRST_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:int64` (X_CHOOSE_THEN `q:int64` (X_CHOOSE_THEN `pin:int64`
       (X_CHOOSE_THEN rest STRIP_ASSUME_TAC)))) o GEN_REWRITE_RULE I [ht_td_book]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ck_tables] o GEN_REWRITE_RULE I [ht_aw_live]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `val(c:byte) = 67`;
    ht_late_select;ht_late_hit;ht_outer_select;ht_td_forward;ARITH] o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  HT_CHAIN_TAC (SPECL [`pc+15185`;ht_at_ctx;ht_td_fetch 152;
    mk_icomb(`word:num->int64`,mk_icomb(`LENGTH:A list->num`,rest))] HT_OUTER_GUARD) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_TD_C_ABORT THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`watch:bool`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_full_replaceable req` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_td_pending req = NONE` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC (fst(EQ_IMP_RULE h)) THEN FIRST_ASSUM MATCH_ACCEPT_TAC);ALL_TAC] THEN
  MP_TAC(ISPEC rest list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN (el 3 ht_td_c_fields)
    (X_CHOOSE_THEN ht_td_c_rows SUBST_ALL_TAC))) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN FIRST_ASSUM CONTR_TAC;ALL_TAC] THEN
  MP_TAC(SPECL (ht_td_c_site @ [`r:x86state`;`pin:int64`;el 3 ht_td_c_fields;ht_td_c_rows]) HT_TD_C_ENTER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_GUARD_FRAME) THEN
  let rhs = `ht_fz_rhs name tms xs` and w = ht_td_c_w in
  MP_TAC(SPECL (ht_td_c_machine @ [`ds:ht_entry list`] @ ht_td_c_info @
    [`name:string`;rhs] @ ht_td_c_inputs @ ht_td_c_args @
    [`req:ht_request`;`tys:type list`;`db:(term list#term)list`;`labels:(num list)list`;`(ht_task_policy job)`]) HT_TD_INSTALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ou_result] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (fun g -> FIRST_ASSUM (fun f ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_ou_frame;GSYM ht_td_c_writes] (MATCH_MP HT_OUTER_GUARD_JOIN (CONJ g f))))) THEN
  MP_TAC(SPECL (ht_td_back_args w @ [`ds:ht_entry list`;`req:ht_request`;`fresh:int64`]) HT_TD_CHOSEN_RECEIPT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL
   [MATCH_MP_TAC HT_TD_BAD THEN EXISTS_TAC `watch:bool` THEN
    FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [ht_td_receipt] h))) THEN
    REWRITE_TAC[ht_td_bad;GSYM (ASSUME `ht_drive_mc = ht_typeddrive_mc`)] THEN
    UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  FIRST_ASSUM (ASSUME_TAC o C MATCH_MP (ASSUME `read RAX t = word 1`)) THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [ht_td_receipt] h))) THEN
  let next = vsubst [rhs,`rhs:term`] ht_td_c_next in
  MP_TAC (SPECL (ht_td_args @ ht_td_row @ map (vsubst [rhs,`rhs:term`]) ht_td_c_tail @ [w]) HT_TD_C_UPDATE) THEN
  ANTS_TAC THENL
   [REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN ASM_REWRITE_TAC[HT_TD_SPLIT];DISCH_TAC] THEN
  ASM_CASES_TAC `watch:bool` THENL
   [(let fact = vsubst [rhs,`rhs:term`] `Var (ht_user name) (typeof rhs) === rhs` in
    MP_TAC(SPECL (ht_td_args @ [ht_td_next_ptr;`more:byte list`] @ striplist dest_pair next @
      [fact;`word 67:int64`;`t:x86state`]) HT_TD_MONITOR_RETURN) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `watch:bool`]) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXISTS_TAC (vsubst [rhs,`rhs:term`] `HDefine name rhs`) THEN REWRITE_TAC[MEM;ht_anchor_fact];
        REWRITE_TAC[ht_an_source;distinctness "ht_request"] THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[ht_an_reference]];ALL_TAC] THEN
    SPEC_TAC (`t:x86state`,`t:x86state`) THEN REWRITE_TAC[EVENTUALLY_IMP_EVENTUALLY] THEN
    X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPECL (map (vsubst [`v:x86state`,`t:x86state`]) (ht_td_report_args `more:byte list`)) HT_TD_REPORT));
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~watch`]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~watch`;ht_td_sp;ht_td_ra;
      WORD_RULE `word_add (word_sub x y) y = x`] o GEN_REWRITE_RULE I [ht_td_receipt]) THEN
    SUBGOAL_THEN (list_mk_comb(`ht_td_returned`,[`pc:num`;ht_td_ret;ht_at_ctx;
      `ht_drive_saved stack ra b x y`;ht_td_next_ptr;`more:byte list`;`t:x86state`])) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ASSUME `bytes_loaded t (word pc) ht_drive_mc`;ht_td_returned;ht_drive_resume;
       ht_td_ra;ht_td_sp;WORD_RULE `word_add (word_sub x y) y = x`];ALL_TAC] THEN
    MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT)] THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN TRY DISCH_TAC THEN
  EXISTS_TAC next THEN ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind]);;

let ht_td_c_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 67 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_C_CASE = prove
 (ht_td_c_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_c_space]) THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TD_C_HANDLER THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`watch:bool`;`fresh:int64`] THEN
  ASM_REWRITE_TAC[]);;
