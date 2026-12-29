(* X checks one of the three exact FLT axiom vectors, consumes the
   matching t and publishes its singleton in the same archive. *)
needs "../../proof/typed_pick.ml";;
needs "../../proof/typed_axiom.ml";;
needs "../../proof/outer_vectors.ml";;

let ht_td_x_writes = new_definition
 `ht_td_x_writes callsp ctx cells ends room limit =
    [(ht_oc_area callsp,3146120);(word_add ctx (word 176),8);(word_add ctx (word 392),8);
     (cells,8*room);(ends,8*(limit+1))]`;;

let ht_td_x_space = new_definition
 `ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let ctx = FST layout in
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let writes = ht_td_x_writes callsp ctx cells ends room limit in
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_ob_layout (pc+15185) callsp ctx cells ends room limit /\
    ht_outer_archive_place (pc+15185) callsp ctx cells ends room limit /\
    ht_outer_compare_place pc callsp layout root pins /\ ht_xa_place callsp ctx axs /\
    ALL (nonoverlapping (word_add ctx (word 400),8)) writes /\
    ht_td_publish_clear a bs pc stack layout classes pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let HT_TD_X_PENDING = prove
 (`!ds tys tms db labels req xs st.
    ht_td_step (ht_task_policy job) (CONS 88 xs) (ds,tys,tms,db,labels,req) = SOME st ==>
    ht_td_pending req = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_step;HT_BIND] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_REPLACEABLE) h)) THEN
  REWRITE_TAC[ht_kind;HD;ARITH]);;

let ht_td_x_data_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more fresh ds tys tms db labels req s.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more F (ds,tys,tms,db,labels,req) fresh s ==>
    LENGTH tms < 2 EXP 64 /\ LENGTH db <= limit /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH tms) /\
    ?used names types nodes.
      used <= room /\
      ht_xa_set (pc+15185) (pc+6691) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
        (read (memory :> bytes64 (FST layout)) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
        axs names types nodes tms s /\
      (!t. ht_protected [(ht_oc_area (word_sub (word_sub stack (word 24)) (word 8)),3146120)] s t ==>
           ht_ot_data (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (word(pc+54))
             (FST layout) cells ends used room limit tms db t)`;;

let HT_TD_X_DATA = prove
 (ht_td_x_data_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_x_space;LET_DEF;LET_END_DEF;ht_td_selected] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_proof_store]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (ASSUME_TAC o (fun h -> MATCH_MP
    (SPEC_ALL (REWRITE_RULE[ht_sg_equipped] HT_SG_EQUIPPED)) h) o
    REWRITE_RULE[GSYM ADD_ASSOC;ARITH] o el 5 o CONJUNCTS o GEN_REWRITE_RULE I [ht_outer_base]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (ASSUME_TAC o el 3 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
    [`used:num`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PATTERNS THEN MAP_EVERY EXISTS_TAC (ht_td_parts [27;28] @ [`tys:type list`]);
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_OUTER_ARCHIVE THEN EXISTS_TAC `s:x86state`] THEN
  ASM_REWRITE_TAC[ht_ot_data]);;

let HT_TD_X_INPUT = prove
 (`!s v xs more tail.
    ht_ax_tail 88 xs more tail /\ xs = [word 33] /\ ht_input s v more ==>
    ht_input s (ht_ax_cursor 88 xs v) tail`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_tail;ht_ax_cursor;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH;ARITH] THEN
  MATCH_MP_TAC HT_XA_TAIL_INPUT THEN EXISTS_TAC `more:byte list` THEN
  UNDISCH_TAC `more = APPEND (CONS (word 116) xs) (CONS (word 10) tail):byte list` THEN
  ASM_REWRITE_TAC[APPEND] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TD_EXIT_CODE = prove
 (`!a bs pc stack ra b x y writes s t.
    ht_td_exit_clear a bs pc stack writes /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\ ht_protected writes s t ==>
    bytes_loaded t (word pc) ht_drive_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\ ht_drive_saved stack ra b x y t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_exit_clear] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ALL_TAC;ALL_TAC;ALL_TAC;MATCH_MP_TAC HT_SAVED] THEN
  TRY (MATCH_MP_TAC HT_CODE_FRAME) THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC]);;

let ht_td_xw = list_mk_comb(`ht_td_x_writes`,[ht_td_call_sp;ht_at_ctx] @ ht_td_parts [6;7;8;9]);;
let ht_td_xnext = list_mk_comb(`ht_ax_cursor`,[`88`;`xs:byte list`;ht_td_next_ptr]);;
let ht_td_x_args = ht_td_args @ ht_td_row @ [`fresh:int64`] @ striplist dest_pair ht_td_st @ [`s:x86state`];;
let ht_td_x_tables = [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`];;

let ht_td_x_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more fresh ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 88 /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more F (ds,tys,tms,db,labels,req) fresh s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_X_BODY = prove
 (ht_td_x_body_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  MP_TAC(SPECL ht_td_x_args HT_TD_X_DATA) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_x_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_publish_clear]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `val(c:byte) = 88`;ht_td_sp;ht_td_ra;
     ht_late_select;ht_late_hit;ht_outer_select;ht_td_forward;ht_td_flag;ARITH] o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_config]) THEN
  SUBGOAL_THEN `LENGTH(xs:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL ([`pc+15185`;`pc+6691`;ht_td_call_sp;`word(pc+54):int64`;ht_at_ctx] @
    map ht_td_fetch [0;32;64] @ ht_td_parts [29] @ ht_td_x_tables @
    [`tms:term list`;`word_add u (word 1):int64`;`xs:byte list`;ht_td_next_ptr;`more:byte list`;
     ht_td_fetch 152] @ ht_td_parts [6;7] @ [`used:num`] @ ht_td_parts [8;9] @
    [`db:(term list#term)list`;`ds:ht_entry list`;`tys:type list`;`labels:(num list)list`;`req:ht_request`])
    HT_TD_XA_HANDLER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`;ht_xa_frame;
    GSYM ht_td_x_writes] THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  MP_TAC(SPECL (ht_td_parts [0;1;2;3;17;18;19;20] @ [ht_td_xw;`s:x86state`;`t:x86state`]) HT_TD_EXIT_CODE) THEN
  ANTS_TAC THENL
   [UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl)) THENL
   [MATCH_MP_TAC HT_TD_REJECT THEN REWRITE_TAC[ht_td_failed;GSYM (ASSUME `ht_drive_mc = ht_typeddrive_mc`)] THEN
    UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_X_PENDING) THEN
  MP_TAC(SPECL [`s:x86state`;ht_td_next_ptr;`xs:byte list`;`more:byte list`;`tail:byte list`] HT_TD_X_INPUT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  UNDISCH_THEN `xs = [word 33]:byte list` (fun _ -> ALL_TAC) THEN
  MP_TAC(SPECL ([`a:int64`;`bs:byte list`] @ ht_td_row @ [`tail:byte list`]) HT_OUTER_NEXT_SUFFIX) THEN
  REWRITE_TAC[ASSUME `val(c:byte) = 88`] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  MP_TAC(ISPECL (ht_td_parts (3--16) @ ht_td_row) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ISPECL (ht_td_parts (3--16) @
    [ht_td_next_ptr;`more:byte list`;`word 116:byte`;`xs:byte list`;`tail:byte list`]) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ARITH] o GEN_REWRITE_RULE I [ht_ax_tail]) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;ht_td_xw;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `tail:byte list`) HT_TD_REPORT) THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC;UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC)] THEN
  ASM_REWRITE_TAC[ht_td_returned;ht_drive_resume;ARITH] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ht_td_xw;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_exit_clear]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC (vsubst [`EL 0 (tms:term list)`,`tm:term`] ht_td_published) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
    [`s:x86state`;`t:x86state`;ht_td_xw;ht_td_xnext;`tail:byte list`;`used:num`;`EL 0 (tms:term list)`])
      HT_TD_PUBLISH) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_ax_cursor] THEN ASM_REWRITE_TAC[]);;

let ht_td_x_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 88 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_X_CASE = prove
 (ht_td_x_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_x_space]) THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TD_X_BODY THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`fresh:int64`] THEN
  ASM_REWRITE_TAC[]);;
