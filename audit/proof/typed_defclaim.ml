(* The pending definition request names both the last declaration
   and the exact theorem to publish. *)
needs "../../proof/typed_reader.ml";;

let ht_td_chosen_receipt_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more watch s t ds req fresh.
    ht_td_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_add ctx (word 504),8)) writes /\
    (watch ==> ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_chosen pc (word_sub stack (word 24)) ctx u c xs more watch ds req fresh s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = ht_td_ra watch pc /\
    read RSP t = word_add (ht_td_sp watch (word_sub stack (word 24))) (word 8) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_receipt pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more watch t`;;

let HT_TD_CHOSEN_RECEIPT = prove
 (ht_td_chosen_receipt_spec,ht_td_receipt_tac ht_td_chosen);;

let ht_td_definition = new_definition
 `ht_td_definition req <=> ?n t p. req = HIntroduce (HDefine n t) p`;;

let HT_TD_DEFINITION = prove
 (`!ctx ds req s. ht_tg_status ctx ds req s ==>
    (ht_td_definition req <=> ~(read (memory :> bytes64 (word_add ctx (word 392))) s = word 0) /\
                               ~ht_td_law req)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_LAW) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_tg_status]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o check(is_cond o concl)) THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ht_td_definition] THEN MESON_TAC[distinctness "ht_request"];
    ASM_REWRITE_TAC[ht_td_definition] THEN
    SUBGOAL_THEN `~(word 1:int64 = word 0)` ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_td_law;ht_subset_entry;injectivity "ht_request"];
    ASM_REWRITE_TAC[ht_td_definition] THEN ASM_MESON_TAC[ht_td_law;ht_subset_entry;injectivity "ht_request"]]);;

let HT_TD_DEF_ROW = prove
 (`!root pins ds pin rows req policy tys tms db labels.
    ht_td_definition req /\ ht_td_last ds req /\ ht_td_manifest root pins ds pin rows /\
    ht_full_live policy (ds,tys,tms,db,labels,req) ==>
    ht_td_pending req = NONE /\
    ?name rhs env i. ht_td_env ds = CONS (name,rhs) env /\ ~(name = "") /\
      i < LENGTH pins /\ pin = ht_pin_at root (SUC i) /\
      MAP val (SND(FST(EL i pins))) = ht_text name /\
      (!args j. ht_decode_slot (LENGTH tms) args = SOME(j,[]) /\ ht_slot tms j (ht_defeq name rhs) ==>
        ht_full_record policy (CONS 116 args) (ds,tys,tms,db,labels,req) =
          SOME(ds,tys,tms,CONS ([],ht_defeq name rhs) db,labels,HIdle))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_definition;ht_td_last;ht_full_live] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`n:string`;`t:term`;`p:term`]) THEN
  ASM_REWRITE_TAC[ht_td_pending] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `before:ht_entry list` SUBST_ALL_TAC)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_LAST_PIN) THEN
  MAP_EVERY EXISTS_TAC [`n:string`;`t:term`;`ht_td_env before`;`LENGTH(ht_consumed before)`] THEN
  ASM_REWRITE_TAC[ht_td_env;ht_td_const;APPEND] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_TD_DEF_RECORD THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

let ht_td_def_space = new_definition
 `ht_td_def_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    !watch. let ctx = FST layout in
       let callsp = ht_td_sp watch (word_sub stack (word 24)) in
       let writes = ht_td_x_writes callsp ctx cells ends room limit in
       ht_td_reader_space a bs pc callsp layout classes root pins symbols nc /\
       ht_ob_layout (pc+15185) callsp ctx cells ends room limit /\
       ht_outer_archive_place (pc+15185) callsp ctx cells ends room limit /\
       ht_td_publish_clear a bs pc stack layout classes pool base cap lb lc lh ids
         ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
       ALL (nonoverlapping (word_add ctx (word 400),8)) writes /\
       ALL (nonoverlapping (word_add ctx (word 504),8)) writes /\
       (watch ==> ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes)`;;

let ht_td_def_w = list_mk_comb(`ht_td_x_writes`,[ht_td_watched_sp;ht_at_ctx] @ ht_td_parts [6;7;8;9]);;
let ht_td_defeq_record =
 `ht_full_record (ht_task_policy job) (CONS 116 (MAP val (xs:byte list))) (ds,tys,tms,db,labels,req) =
    SOME(ds,tys,tms,CONS ([],ht_defeq name rhs) db,labels,HIdle)`;;

let ht_td_def_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s fresh.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_def_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 116 /\ ht_td_definition req /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_DEF_BODY = prove
 (ht_td_def_body_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_def_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPEC `watch:bool`) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_publish_clear]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_proof_store]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_book]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_ck_tables] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ht_aw_live]) THEN
  MP_TAC(INST [`(ht_task_policy job)`,`policy:term->bool`] (SPEC_ALL HT_TD_DEF_ROW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL (ht_td_call_args @ [`fresh:int64`;`F`;`i:num`;`pin:int64`;`name:string`]) HT_TD_READER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (STRIP_ASSUME_TAC o
    REWRITE_RULE[ASSUME `ht_td_env ds = CONS (name:string,rhs:term) env`])] THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ASSUME `val(c:byte) = 116`;
    ht_td_flag;ARITH] (GEN_REWRITE_RULE I [ht_td_chosen] h)))) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_DEFINITION) THEN
  SUBGOAL_THEN `~(fresh:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MP_TAC(CONJUNCT1(EQ_MP h (ASSUME `ht_td_definition req`)))) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `read RIP s = word((pc+15185)+607)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_late_select;ht_late_hit;ht_outer_select;ARITH];ALL_TAC] THEN
  let w = ht_td_def_w in
  MP_TAC(SPECL ([`pc+15185`;`pc+6691`;ht_td_watched_sp;`ht_td_ra watch pc`;ht_at_ctx;`pin:int64`] @
    map ht_td_fetch [0;32;64] @ [`tp:int64`;`[]:int16 list`] @ ht_td_x_tables @
    [`tms:term list`;`word_add u (word 1):int64`;`xs:byte list`] @ ht_td_parts [5;6;7] @
    [`used:num`] @ ht_td_parts [8;9] @ [`db:(term list#term)list`;`env:(string#term)list`;`name:string`;
      `rhs:term`;ht_td_defeq_record]) HT_OT_PUBLISH) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    X_GEN_TAC `j:num` THEN FIRST_ASSUM (fun h -> MATCH_ACCEPT_TAC (SPECL [`MAP val (xs:byte list)`;`j:num`] h));
    DISCH_THEN HT_CHAIN_TAC] THENL
   [REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN MATCH_MP_TAC HT_OUTER_ARCHIVE THEN
    EXISTS_TAC `s:x86state` THEN REWRITE_TAC[ht_ot_data] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ot_frame;GSYM ht_td_x_writes] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  MP_TAC(SPECL (ht_td_back_args w @ [`ds:ht_entry list`;`req:ht_request`;`fresh:int64`]) HT_TD_CHOSEN_RECEIPT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL ht_td_singleton_args HT_TD_SINGLETON) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `ht_defeq name rhs` THEN CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM (fun h -> ASSUME_TAC(CONJUNCT2(EQ_MP h (ASSUME `ht_td_definition req`)))) THEN
    FIRST_ASSUM (fun h -> MP_TAC(CONJUNCT2(REWRITE_RULE[ht_an_watch] (EQ_MP h (ASSUME `watch:bool`))))) THEN
    CONV_TAC WORD_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP (ARITH_RULE `2 < x ==> 1 < x`) (ASSUME `2 < val (fresh:int64)`)) THEN
    UNDISCH_TAC `~ht_td_law req` THEN
    REWRITE_TAC[ASSUME `ht_td_law req <=> 1 < val (fresh:int64)`] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(GEN_REWRITE_RULE I [ht_td_receipt] h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h k))))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  MATCH_MP_TAC(SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
    [`s:x86state`;`t:x86state`;w;ht_td_next_ptr;`more:byte list`;`used:num`;`ht_defeq name rhs`])
    HT_TD_PUBLISH) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;

let ht_td_def_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_def_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    (val c = 116 /\ ht_td_definition req) /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_DEF_CASE = prove
 (ht_td_def_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_def_space]) THEN
  SUBGOAL_THEN `~ht_td_law req` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_td_definition req` THEN REWRITE_TAC[ht_td_definition;ht_td_law] THEN
    MESON_TAC[ht_subset_entry;injectivity "ht_request"];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TD_DEF_BODY THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`watch:bool`;`fresh:int64`] THEN
  ASM_REWRITE_TAC[]);;
