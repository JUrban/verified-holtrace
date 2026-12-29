(* The unqualified declarations enter the old export gate, which
   skips the slash handler. Preserve the full graph lower bound. *)
needs "../../proof/late_decl.ml";;

let ht_td_decl_call_spec =
 `!pc stack layout classes a xs k tys tms types old.
    ht_td_decl k /\ k < 256 /\
    ht_wrapper_space layout ht_dispatch_mc (pc+229) (word_sub stack (word 8)) a xs classes ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\ ht_static pc classes s /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
          ht_late_decl_call a xs k pc stack (FST layout) 54 s /\
          ht_known types old layout tys tms s)
     (\t. read RIP t = word(pc+54) /\ read RSP t = stack /\
          (read RAX t = word 0 \/
           ?us vs. ht_known types old layout us vs t /\
             (!db labels pending.
                ht_advance (CONS k (MAP val xs)) (tys,tms,db,labels,pending) =
                  SOME(us,vs,db,labels,pending))))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_writable layout (word_sub stack (word 8))) s t)`;;

let HT_TD_DECL_CALL = prove
 (ht_td_decl_call_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_late_decl_call;ht_static] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_DECL) THEN
  SUBGOAL_THEN `~(k = 47)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN MP_TAC(SPECL [`pc:num`;`k:num`] HT_LATE_DECL_GATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_AT_BRANCH)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun f -> ASSUME_TAC(MATCH_MP HT_BRANCH_DECLS (CONJ h f)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_at_branch]) THEN
  MP_TAC(SPECL (ht_td_types_args @ [`k:num`;mk_var("layout",type_of ht_layout_tm);
     `tys:type list`;`tms:term list`;`xs:byte list`;`a:int64`;`classes:int64`;
     `pc + 229`;`word_sub stack (word 8):int64`;`word(pc+54):int64`]) HT_ROUTE_LAYOUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_digits;ht_shorts;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_digits;ht_shorts;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_wrapper_frame;ht_protected;READ_COMPONENT_COMPOSE])) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE;
    WORD_RULE `word_add (word_sub x y) y = x`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`a':int64`;`n:num`]) THEN ASM_REWRITE_TAC[]);;

let HT_TD_CAPACITY = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors ==> cap < 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config;ht_sg_layout;ht_ev_layout;ht_ev_place;
    ht_suite_layout;ht_sq_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  UNDISCH_TAC `cap <= 2 EXP 61` THEN ARITH_TAC);;

let ht_td_shared_post_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u c xs more ds tys tms db labels req t.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ~(val c = 88) /\
    ht_td_returned pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more t /\
    (~(read RAX t = word 0) ==>
       read (memory :> bytes64 (word_add (FST layout) (word 400))) t = word(val c) /\
       ?post. ht_set_advance (CONS (val c) (MAP val xs)) (tys,tms,db,labels,ht_td_pending req) = SOME post /\
          ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
            (word_add u (word(2 + LENGTH xs))) more post t /\
          (ht_overlay_filter (val c) post ==>
           ?st'. ht_td_step (ht_task_policy job) (CONS (val c) (MAP val xs)) (ds,tys,tms,db,labels,req) = SOME st' /\
          ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
           ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
           (word_add u (word(2 + LENGTH xs))) more st' t))
    ==> eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) t`;;

let ht_td_shared_post_args =
  ht_td_args @ [`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] @ striplist dest_pair ht_td_st @ [`t:x86state`];;

let ht_td_old = `(tys:type list,tms:term list,db:(term list#term)list,
                   labels:(num list)list,ht_td_pending req)`;;

let ht_td_post = `(us:type list,vs:term list,db':(term list#term)list,
                    labels':(num list)list,pending:ht_rule option)`;;

let HT_TD_SHARED_POST = prove
 (ht_td_shared_post_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_returned] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL
   [MATCH_MP_TAC HT_TD_REJECT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_resume;ASSUME `ht_drive_mc = ht_typeddrive_mc`]) THEN
    ASM_REWRITE_TAC[ht_td_failed];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> MP_TAC(MATCH_MP h (ASSUME `~(read RAX t = word 0)`))) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (itlist X_CHOOSE_THEN (striplist dest_pair ht_td_post) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_CAPACITY) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_READY (CONJ h k)))) THEN
  MP_TAC(SPECL ([ht_td_old;`val(c:byte)`;`MAP val (xs:byte list)`;ht_at_ctx] @
     striplist dest_pair ht_td_post @ [`ps:(num#num)list`;`t:x86state`;`base:int64`;`cap:num`]) HT_OG_NEED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC HT_TD_POST_ACCEPT THEN MAP_EVERY EXISTS_TAC [`more:byte list`;ht_td_post;`read RAX t`] THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ht_td_active;HT_TD_SAME] THEN
  ASM_REWRITE_TAC[GSYM ht_td_active;EXISTS_PAIR_THM]);;

let ht_td_export_back_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more s t.
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_late_decl_route u pc (word_sub stack (word 24)) ctx (SOME(c,xs,more)) s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_returned pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc`;;

let HT_TD_EXPORT_BACK = prove
 (ht_td_export_back_spec,
  ht_td_back_tac (REWRITE_RULE[ht_late_decl_call;FST;SND] (CONJUNCT2 ht_late_decl_route)));;

let ht_td_decl_space = new_definition
 `ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let writes = ht_writable layout callsp in
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 400),8)) writes`;;

let ht_td_decl_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl (val c) /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_drive_saved stack ra b x y s /\ bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_tg_status (FST layout) ds req s /\
    read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word(val c) /\
    ht_late_decl_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_decl_body_args = ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @ [`s:x86state`];;

let HT_TD_DECL_BODY = prove
 (ht_td_decl_body_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_decl_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_slot_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_DECL) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_place]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  ht_td_term_link_tac THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ev_save]) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[FST;SND] o CONJUNCT1 o GEN_REWRITE_RULE I [ht_late_decl_route]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_outer_base]) THEN
  MP_TAC(ISPECL (ht_td_parts (3--16) @ ht_td_row) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL ([`pc:num`;ht_td_ret;layout;`classes:int64`;`word_add u (word 1):int64`;`xs:byte list`;
    `val(c:byte)`;`tys:type list`;`tms:term list`] @ ht_td_types_args) HT_TD_DECL_CALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)] THEN
    MATCH_MP_TAC HT_PLACE_ROUTE THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = list_mk_comb(`ht_writable`,[layout;ht_td_call_sp]) in
  MP_TAC(SPECL (filter ((<>) `watch:bool`) (ht_td_back_args w)) HT_TD_EXPORT_BACK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL ht_td_shared_post_args HT_TD_SHARED_POST) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  FIRST_ASSUM (ASSUME_TAC o SPECL [`db:(term list#term)list`;`labels:(num list)list`;`ht_td_pending req`]) THEN
  MP_TAC(SPECL (striplist dest_pair ht_td_st @ [`val(c:byte)`;`MAP val (xs:byte list)`;
    `us:type list`;`vs:term list`]) HT_TD_DECL_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_returned]) THEN
  MP_TAC(SPECL (ht_td_args @ ht_td_row @ ht_td_change_args @
    [w;`us:type list`;`vs:term list`;`types:num->type->bool`]) HT_TD_SLOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  let subst = vsubst [`us:type list`,`tys:type list`;`vs:term list`,`tms:term list`] in
  EXISTS_TAC (subst ht_td_old) THEN
  ASM_SIMP_TAC[HT_SET_OTHER;HT_TD_DECL_KIND;prove(`~((if b then 1 else 2) = 3)`,COND_CASES_TAC THEN ARITH_TAC)] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_td_active;ht_td_state;ht_outer_active] o
       check (fun h -> fst(strip_comb(concl h)) = `ht_td_active`)) THEN SIMP_TAC[];
    DISCH_TAC THEN EXISTS_TAC (subst ht_td_st) THEN ASM_SIMP_TAC[]]);;

let ht_td_decl_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    (ht_td_decl (val c) /\ ~(val c = 99)) /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_DECL_CASE = prove
 (ht_td_decl_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_decl_space]) THEN
  SUBGOAL_THEN `~(val(c:byte) = 65) /\ ~(val c = 68) /\ ~(val c = 98) /\
                ~(val c = 116) /\ ~(val c = 100) /\ ~(val c = 67) /\ ~(val c = 88) /\ 97 <= val c`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ht_td_decl (val(c:byte))` THEN REWRITE_TAC[ht_td_decl] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`fresh:int64`;`t:x86state`] THEN
  DISCH_THEN (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  MATCH_MP_TAC (SPECL (map (vsubst [`t:x86state`,`s:x86state`]) ht_td_decl_body_args) HT_TD_DECL_BODY) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  ASM_REWRITE_TAC[ht_td_flag;ht_td_sp;ht_td_ra;ht_late_select;ht_late_hit;ht_outer_select;HT_OUTER_C_OFFSET] THEN
  ASM_CASES_TAC `val(c:byte) = 101` THEN ASM_REWRITE_TAC[ARITH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_late_decl_route;ht_late_decl_call;FST;SND;ARITH]);;
