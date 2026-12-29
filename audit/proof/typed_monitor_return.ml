(* The monitor may change the requirement cursor, and leaves the new
   proof and the other fields of the typed loop intact. *)
needs "../../proof/typed_monitor.ml";;

let ht_td_monitor_writes = new_definition
 `ht_td_monitor_writes stack ctx =
    [ht_an_scratch (word_sub (word_sub stack (word 24)) (word 8));(word_add ctx (word 496),16)]`;;

let ht_td_monitor_space = new_definition
 `ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let ctx = FST layout in
    let writes = ht_td_monitor_writes stack ctx in
    ht_td_monitor pc (word_sub (word_sub stack (word 24)) (word 8)) layout vr vectors /\
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_fixed_clear pc ctx root pins axs vr vectors writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ht_td_book_clear a bs layout ind opbase bijbase size root pins writes /\
    ALL (nonoverlapping (word_add ctx (word 152),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 400),8)) writes`;;

let ht_td_mon_w = list_mk_comb(`ht_td_monitor_writes`,[`stack:int64`;ht_at_ctx]);;

let ht_td_now_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req s.
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input (ds,tys,tms,db,labels,req) s ==>
    ht_outer_suffix a bs u input /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_tg_status (FST layout) ds req s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s`;;

let HT_TD_ACTIVE_NOW = prove
 (ht_td_now_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_active;ht_td_state;ht_outer_active] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_fields;ht_td_eof_inputs] o MATCH_MP HT_TD_NOW) THEN
  ASM_REWRITE_TAC[]);;

let ht_td_monitor_keep_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req s t.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input (ds,tys,tms,db,labels,req) s /\
    ht_anchor_effect (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) s t /\
    ht_td_required job (FST layout) ds vr vectors t ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input (ds,tys,tms,db,labels,req) t`;;

let HT_TD_MONITOR_KEEP = prove
 (ht_td_monitor_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_monitor_space;LET_DEF;LET_END_DEF;ht_td_exit_clear;
    ht_anchor_effect;GSYM ht_td_monitor_writes] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_ACTIVE_NOW) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  let w = ht_td_mon_w and s = `s:x86state` in
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_RUN_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_td_extra] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_TD_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [w;s];
      MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w;
      MATCH_MP_TAC HT_TD_BOOK_KEEP THEN MAP_EVERY EXISTS_TAC [s;w]] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[fst HT_ANCHOR_EXEC];
    MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[fst HT_OG_EXEC];
    MATCH_MP_TAC HT_TD_STATUS_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[]]);;

let ht_td_receipt = new_definition
 `ht_td_receipt pc stack ctx keep u tail watch s <=>
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    read RIP s = ht_td_ra watch pc /\ read RSP s = word_add (ht_td_sp watch stack) (word 8) /\
    read RBX s = ctx /\ read R12 s = u /\ read R13 s = word(LENGTH tail) /\ ht_input s u tail /\
    (watch ==> read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54) /\
      ~(read (memory :> bytes64 (word_add ctx (word 504))) s = word 0)) /\ keep s`;;

let ht_td_receipt_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more watch s t.
    ht_td_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_add ctx (word 504),8)) writes /\
    (watch ==> ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_landing pc (word_sub stack (word 24)) ctx u c xs more watch s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = ht_td_ra watch pc /\
    read RSP t = word_add (ht_td_sp watch (word_sub stack (word 24))) (word 8) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_receipt pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more watch t`;;

let ht_td_receipt_tac landing =
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_exit_clear;landing;ht_claim_regs;ht_td_receipt] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  let ws = `writes:(int64#num)list` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC
      [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN SUBGOAL_THEN `watch:bool` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP h (ASSUME `watch:bool`))) THEN
    MAP_EVERY (fun q -> MP_TAC(SPECL [q;ws;s;`t:x86state`] HT_OUTER_WORD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC])
     [ht_td_call_sp;`word_add ctx (word 504):int64`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_an_watch]) THEN SIMP_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [ws;s] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC];;

let HT_TD_RECEIPT = prove (ht_td_receipt_spec,ht_td_receipt_tac ht_td_landing);;

let HT_TD_MONITOR_DONE = prove
 (`!pc stack ctx ra b x y a bs u input s t tag.
    ht_td_receipt pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      u input T s /\ ht_outer_suffix a bs u input /\
    read (memory :> bytes64 (word_add ctx (word 400))) s = tag /\
    ht_td_exit_clear a bs pc stack (ht_td_monitor_writes stack ctx) /\
    ALL (nonoverlapping (word_add ctx (word 400),8)) (ht_td_monitor_writes stack ctx) /\
    ht_anchor_effect (word_sub (word_sub stack (word 24)) (word 8)) ctx s t /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) ==>
    ht_td_returned pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y) u input t /\
    read (memory :> bytes64 (word_add ctx (word 400))) t = tag`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_receipt;ht_td_exit_clear;ht_anchor_effect;ht_claim_regs;
     ht_td_returned;ht_drive_resume;GSYM ht_td_monitor_writes] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  let ws = `ht_td_monitor_writes stack ctx` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[fst HT_OG_EXEC]);;

let ht_td_published = `(ds:ht_entry list,tys:type list,tms:term list,
    CONS ([]:term list,tm:term) db,labels:(num list)list,HIdle)`;;

let ht_td_monitor_return_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req tm tag s.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_receipt pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
       u input T s /\
    read RAX s = word 1 /\
    read (memory :> bytes64 (word_add (FST layout) (word 400))) s = tag /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) /\
    (ht_an_source (FST layout) tms tm s \/ req = HIdle /\ ?before. db = CONS ([],tm) before) /\
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input (ds,tys,tms,db,labels,req) s ==>
    eventually x86
     (\t. ht_td_returned pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
           u input t /\
          read (memory :> bytes64 (word_add (FST layout) (word 400))) t = tag /\
          ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
           ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
           u input (ds,tys,tms,db,labels,req) t) s`;;

let HT_TD_MONITOR_RETURN = prove
 (ht_td_monitor_return_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_monitor_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_ACTIVE_NOW) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_book]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LENGTH](MATCH_MP HT_TD_COUNTS (CONJ h k))))) THEN
  MP_TAC(SPECL ([ht_at_ctx;`ds:ht_entry list`;`req:ht_request`;`s:x86state`] @ ht_td_parts [6;7;8;9] @
     [`tms:term list`;`db:(term list#term)list`;`tm:term`]) HT_TD_MONITOR_SOURCE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (ASSUME_TAC o (fun h -> MATCH_MP
    (SPEC_ALL (REWRITE_RULE[ht_sg_equipped] HT_SG_EQUIPPED)) h) o
    REWRITE_RULE[GSYM ADD_ASSOC;ARITH] o el 5 o CONJUNCTS o GEN_REWRITE_RULE I [ht_outer_base]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_sp;ht_td_ra;
    WORD_RULE `word_add (word_sub x (word 16)) (word 8):int64 = word_sub x (word 8)`] o
    GEN_REWRITE_RULE I [ht_td_receipt]) THEN
  MP_TAC(SPECL ([`pc:num`;ht_td_call_sp] @ ht_td_parts [4;32;33] @ [`tys:type list`;`tms:term list`] @
    [`tm:term`;`ds:ht_entry list`]) HT_TD_MONITOR_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`] THEN STRIP_TAC THEN
  MP_TAC(SPECL ([`pc:num`;`stack:int64`;ht_at_ctx] @ ht_td_parts [17;18;19;20;0;1] @
      [`u:int64`;`input:byte list`;`s:x86state`;`t:x86state`;`tag:int64`]) HT_TD_MONITOR_DONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TD_MONITOR_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_td_singleton_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 116 /\
    ht_td_receipt pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
       (word_add u (word(2 + LENGTH xs))) more watch s /\
    (~(read RAX s = word 0) ==>
      read RAX s = word 1 /\
      read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word 116 /\
      ?tm. ht_full_record (ht_task_policy job) (CONS 116 (MAP val xs)) (ds,tys,tms,db,labels,req) =
             SOME(ds,tys,tms,CONS ([],tm) db,labels,HIdle) /\
        (watch ==> ?d. MEM d ds /\ tm = ht_anchor_fact d) /\
        ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
          ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
          (word_add u (word(2 + LENGTH xs))) more (ds,tys,tms,CONS ([],tm) db,labels,HIdle) s) ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_singleton_args =
  ht_td_args @ [`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`;`watch:bool`] @
    striplist dest_pair ht_td_st @ [`t:x86state`];;

let HT_TD_SINGLETON = prove
 (ht_td_singleton_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ASM_CASES_TAC `read RAX s = word 0` THENL
   [MATCH_MP_TAC HT_TD_BAD THEN EXISTS_TAC `watch:bool` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_td_receipt;ASSUME `ht_drive_mc = ht_typeddrive_mc`]) THEN
    FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(CONJUNCTS (check (is_conj o concl) h))) THEN
      ASSUME_TAC(CONJUNCT1 h)) THEN ASM_SIMP_TAC[ht_td_bad];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> STRIP_ASSUME_TAC(MATCH_MP h (ASSUME `~(read RAX s = word 0)`))) THEN
  ASM_CASES_TAC `watch:bool` THENL
   [MP_TAC(SPECL (ht_td_args @ [ht_td_next_ptr;`more:byte list`;`ds:ht_entry list`;`tys:type list`;
      `tms:term list`;`CONS ([]:term list,tm:term) db`;`labels:(num list)list`;`HIdle`;`tm:term`;`word 116:int64`;`s:x86state`])
      HT_TD_MONITOR_RETURN) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `watch:bool`]) THEN ASM_REWRITE_TAC[CONS_11] THEN DISJ2_TAC THEN
      EXISTS_TAC `db:(term list#term)list` THEN REFL_TAC;ALL_TAC] THEN
    SPEC_TAC (`s:x86state`,`s:x86state`) THEN REWRITE_TAC[EVENTUALLY_IMP_EVENTUALLY] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC;
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~watch`;ht_td_sp;ht_td_ra;
      WORD_RULE `word_add (word_sub x y) y = x`] o GEN_REWRITE_RULE I [ht_td_receipt]) THEN
    SUBGOAL_THEN (list_mk_comb(`ht_td_returned`,[`pc:num`;ht_td_ret;ht_at_ctx;
      `ht_drive_saved stack ra b x y`;ht_td_next_ptr;`more:byte list`;`s:x86state`])) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ASSUME `bytes_loaded s (word pc) ht_drive_mc`;ht_td_returned;ht_drive_resume];ALL_TAC]] THENL
   [MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT);
    MATCH_MP_TAC(SPECL (map (vsubst [`s:x86state`,`t:x86state`]) (ht_td_report_args `more:byte list`)) HT_TD_REPORT)] THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN
  TRY DISCH_TAC THEN EXISTS_TAC ht_td_published THEN ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind]);;
