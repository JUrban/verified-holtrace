(* The shared record store and the extra state for declarations.
   The loop can write two stack slots below the three saved registers.
   The extension invariant owns no bytes in this area. *)
needs "../../proof/typed_reset.ml";;
needs "../../proof/input_suffix.ml";;

let ht_td_guard = new_definition
 `ht_td_guard stack P s <=>
    !t. ht_protected [(word_sub stack (word 40),40)] s t ==> P t`;;

let HT_TD_NOW = prove
 (`!stack P s. ht_td_guard stack P s ==> P s`,
  REWRITE_TAC[ht_td_guard;ht_protected] THEN MESON_TAC[]);;

let HT_TD_GUARD_KEEP = prove
 (`!stack P s t. ht_td_guard stack P s /\
    ht_protected [(word_sub stack (word 40),40)] s t ==> ht_td_guard stack P t`,
  REWRITE_TAC[ht_td_guard;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let HT_TD_FRAME = prove
 (`!stack s t. ht_drive_frame (word_sub stack (word 24)) s t ==>
    ht_protected [(word_sub stack (word 40),40)] s t`,
  REWRITE_TAC[ht_drive_frame] THEN HT_PROTECT_TAC);;

let HT_TD_START_FRAME = prove
 (`!stack s t u. read memory t = read memory s /\ ht_drive_init_frame stack t u ==>
    ht_protected [(word_sub stack (word 40),40)] s u`,
  SUBGOAL_THEN `!stack t u. ht_drive_init_frame stack t u ==>
    ht_protected [(word_sub stack (word 40),40)] t u` MP_TAC THENL
   [REWRITE_TAC[ht_drive_init_frame] THEN HT_PROTECT_TAC;
    REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]]);;

let ht_td_fields = new_definition
 `ht_td_fields job pc ctx extra (ds,tys,tms,db,labels,req) s <=>
    (?left. ht_td_eof_inputs job pc ctx ds req left s) /\
    extra (ds,tys:type list,tms:term list,db:(term list#term)list,labels:(num list)list,req) s`;;

let ht_td_state = new_definition
 `ht_td_state job pc stack ctx run extra a bs (ds,tys,tms,db,labels,req) s <=>
    run (a:int64) (bs:byte list) (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_guard stack (ht_td_fields job pc ctx extra (ds,tys,tms,db,labels,req)) s`;;

let ht_td_rows = new_definition
 `ht_td_rows policy pc stack ctx state_ok keep <=>
    (!st bs a c xs rest.
      ht_full_live policy st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_td_route a pc stack ctx (SOME(c,xs,rest)) s /\ state_ok a bs st s)
       (\s. (ht_td_out pc stack (word 0) s /\ keep s) \/
            (?tail st'. ht_ax_tail (val c) xs rest tail /\
             ht_td_resume (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail pc stack ctx s /\
             ht_td_step policy (CONS (val c) (MAP val xs)) st = SOME st' /\
             state_ok (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail st' s)))`;;

let HT_TD_COMPOSE = prove
 (`!pc stack ctx run extra keep.
    (!a bs tys tms db labels req s. run a bs (tys,tms,db,labels,req) s ==>
       ht_quartet_at pc (word_sub stack (word 24)) s) /\
    ht_drive_mc = ht_typeddrive_mc /\
    ht_export_contract T pc (word_sub stack (word 24)) ctx run keep ([],(ht_task_goal job)) /\
    ht_td_rows (ht_task_policy job) pc (word_sub stack (word 24)) ctx
       (ht_td_state job pc stack ctx run extra) keep ==>
    ht_td_contract (ht_task_policy job) pc (word_sub stack (word 24)) ctx
       (ht_td_state job pc stack ctx run extra) keep (ht_td_target job)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reader") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "code")
    (CONJUNCTS_THEN2 (LABEL_TAC "run") (LABEL_TAC "rows"))) THEN
  USE_THEN "run" (fun th ->
    let k,f = CONJ_PAIR (REWRITE_RULE[ht_export_contract] th) in
    LABEL_TAC "saved" k THEN LABEL_TAC "frame" (CONJUNCT1 f)) THEN
  REWRITE_TAC[ht_td_contract] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_td_state] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun h -> USE_THEN "reader" (fun th ->
      ACCEPT_TAC (MATCH_MP th h))) (K ALL_TAC));ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_td_state] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun h -> USE_THEN "saved" (fun th ->
      ACCEPT_TAC (MATCH_MP th h))) (K ALL_TAC));
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "frame" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_FRAME) THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM;ht_td_state] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_TD_GUARD_KEEP THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM;ht_td_state;hoare] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_fields] o MATCH_MP HT_TD_NOW) THEN
    USE_THEN "code" (fun code -> USE_THEN "run" (fun run ->
       FIRST_ASSUM (fun live -> FIRST_ASSUM (fun space ->
         MP_TAC (MATCH_MP HT_TD_EOF_HANDLER (CONJ code (CONJ run (CONJ live space)))))))) THEN
    REWRITE_TAC[hoare] THEN DISCH_THEN(MATCH_MP_TAC o SPEC `s:x86state` o SPEC `left:(num list)list`) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "rows" (ACCEPT_TAC o REWRITE_RULE[ht_td_rows])]);;

let HT_TD_PLAN_LENGTH = prove
 (`LENGTH (ht_task_vectors job) < 2 EXP 64`,
  REWRITE_TAC[ht_task_vectors;LENGTH_MAP;LENGTH_REVERSE;HT_TASK_FIELDS]);;

let ht_td_space = new_definition
 `ht_td_space stack ctx pc <=>
    nonoverlapping (ctx,512) (word_sub stack (word 40),40) /\
    nonoverlapping (word pc:int64,25867) (word_sub stack (word 40),40)`;;

let ht_td_flags = new_definition
 `ht_td_flags job ctx s <=>
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
    read (memory :> bytes64 (word_add ctx (word 504))) s = word (LENGTH (ht_task_vectors job))`;;

let HT_TD_START_FLAGS = prove
 (`!pc stack ctx s t.
    ht_td_space stack ctx pc /\
    ht_protected [(word_sub stack (word 40),40)] s t /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
    ht_td_flags job ctx s ==> ht_td_eof_inputs job pc ctx [] HIdle (ht_task_vectors job) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_space;ht_td_flags] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_same_words (ctx,512) s t` MP_TAC THENL
   [MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `[(word_sub stack (word 40):int64,40)]` THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  REWRITE_TAC[ht_same_words] THEN DISCH_TAC THEN
  REWRITE_TAC[ht_td_eof_inputs;ht_tg_status;LET_DEF;LET_END_DEF;HT_TASK_START;
    HT_TD_PLAN_LENGTH;FILTER;LENGTH] THEN ASM_SIMP_TAC[ARITH] THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_protected;ALL] o check (fun h ->
    fst(strip_comb(concl h)) = `ht_protected`)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE;
    fst HT_ANCHOR_EXEC;fst HT_OG_EXEC]) THEN
  REWRITE_TAC[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE;fst HT_ANCHOR_EXEC;fst HT_OG_EXEC] THEN
  REWRITE_TAC[WORD_ADD] THEN RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD]) THEN
  CONJ_TAC THEN W(fun (asl,w) ->
    let th = find (fun (_,h) -> is_eq (concl h) && rhs (concl h) = rhs w) asl in
    ONCE_REWRITE_TAC[SYM(snd th)]) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_TD_FIELDS_START = prove
 (`!pc stack ctx s extra.
    ht_td_space stack ctx pc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
    ht_td_flags job ctx s /\ ht_td_guard stack (extra ht_full_initial) s
    ==> ht_td_guard stack (ht_td_fields job pc ctx extra ht_full_initial) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_initial;ht_td_guard;ht_td_fields] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  EXISTS_TAC `(ht_task_vectors job)` THEN MATCH_MP_TAC HT_TD_START_FLAGS THEN
  MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_td_prepare_state_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws root pins s extra.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_sg_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_space stack (FST layout) (pc+114) /\
    ht_td_entry a bs pc stack ra b x y (FST layout) root pins s /\
    ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s /\
    ht_sg_goal (FST layout) ptr ws s /\ ht_td_flags job (FST layout) s /\
    (ht_names_ready [] (MAP SND (MAP FST pins)) ==> ht_td_guard stack (extra ht_full_initial) s)
    ==> ht_td_prepare a bs stack ra b x y pins
     (ht_td_state job (pc+114) stack (FST layout)
       (ht_td_run (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
          ra b x y ptr ws) extra) s`;;

let HT_TD_PREPARE_STATE = prove
 (ht_td_prepare_state_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_entry;HT_TYPED_BYTES] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_td_entry`)) THEN
  REWRITE_TAC[ht_td_prepare] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_full_initial;ht_td_state;ht_td_pending] THEN CONJ_TAC THENL
   [MP_TAC (INST [`pc+114`,`pc:num`] (SPEC_ALL HT_TD_RUN_PREPARE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o SPECL [`body:byte list`;`u:x86state`])] THEN
    ASM_REWRITE_TAC[ht_initial];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_reset]) THEN
  REWRITE_TAC[GSYM ht_full_initial] THEN MATCH_MP_TAC HT_TD_GUARD_KEEP THEN
  EXISTS_TAC `s:x86state` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_FIELDS_START THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HT_TD_START_FRAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_TD_STORAGE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws
    ==> ht_drive_storage a bs pc stack`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_layout;ht_ev_layout;ht_ev_place;ht_suite_layout;
    ht_queue_boot;ht_boot;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TD_PREPARE_ACTIVE = prove
 (`!a bs stack ra b x y pins pc ctx run extra s.
    ht_td_prepare a bs stack ra b x y pins (ht_td_state job pc stack ctx run extra) s ==>
    ht_td_prepare a bs stack ra b x y pins
      (ht_td_state job pc stack ctx (ht_outer_active a bs run) extra) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_prepare;ht_full_initial;ht_td_state;ht_outer_active] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`body:byte list`;`t:x86state`;`u:x86state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[ht_outer_suffix] THEN
  EXISTS_TAC `ht_magic` THEN REWRITE_TAC[HT_HEADER_LENGTH]);;

let ht_td_records_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws root pins extra.
    ht_drive_mc = ht_typeddrive_mc /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    ht_sg_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_space stack (FST layout) (pc+114) /\ MAP val ws = ht_expected_term (ht_task_goal job) /\
    ht_td_rows (ht_task_policy job) (pc+114) (word_sub stack (word 24)) (FST layout)
      (ht_td_state job (pc+114) stack (FST layout)
        (ht_outer_active a bs (ht_td_run (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
          ra b x y ptr ws)) extra) (ht_drive_saved stack ra b x y)
    ==> hoare x86
      (\s. ht_td_entry a bs pc stack ra b x y (FST layout) root pins s /\
           ht_td_reset layout classes cells ends room limit pool base cap lb lc lh ids s /\
           ht_sg_goal (FST layout) ptr ws s /\ ht_td_flags job (FST layout) s /\
           (ht_names_ready [] (MAP SND (MAP FST pins)) ==> ht_td_guard stack (extra ht_full_initial) s))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_task_check job (MAP val bs) = SOME ds /\ ht_task_result job (MAP ht_translate ds)))`;;

(* The shared operand decoder reserves this subrange in both copies.
   The reader call targets the first one, at 229+783 in the driver. *)
let HT_QUARTET_CODE = BYTES_LOADED_SUBPROGRAM_RULE ht_dispatch_mc ht_quartet_mc 783;;

let HT_QUARTET_LIVE = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
     ra b x y ptr ws a bs u input tys tms db labels req s.
    ht_td_space stack (FST layout) pc ==>
    (ht_outer_active a bs (ht_td_run pc stack layout classes cells ends room limit pool
        base cap lb lc lh ids ra b x y ptr ws) u input (tys,tms,db,labels,req) s ==>
     ht_quartet_at pc (word_sub stack (word 24)) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_active;ht_td_space;ht_td_run;ht_with_exports;
    ht_ev_run;LET_DEF;LET_END_DEF;ht_ev_restrict;ht_i_state;ht_ready;ht_static;ht_quartet_at] THEN
  STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP HT_QUARTET_CODE) THEN REWRITE_TAC[GSYM ADD_ASSOC;ARITH];
    NONOVERLAPPING_TAC]);;

let HT_TD_RECORDS = prove
 (ht_td_records_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_STORAGE) THEN
  MP_TAC(INST [`pc+114`,`pc:num`] (SPEC_ALL HT_TD_RUN_CONTRACT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN (vsubst [ht_at_ctx,`ctx:int64`]
    `ht_td_contract (ht_task_policy job) (pc+114) (word_sub stack (word 24)) ctx
      (ht_td_state job (pc+114) stack ctx
        (ht_outer_active a bs (ht_td_run (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
          ra b x y ptr ws)) extra) (ht_drive_saved stack ra b x y) (ht_td_target job)`)
    ASSUME_TAC THENL [MATCH_MP_TAC HT_TD_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC HT_QUARTET_LIVE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC HT_OUTER_ACTIVE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun contract ->
    let state = el 4 (snd(strip_comb(concl contract))) in
    let var = find (fun t -> fst(dest_var t) = "state_ok") (frees(concl(SPEC_ALL HT_TD_ENTRY))) in
    MP_TAC(INST [ht_at_ctx,`ctx:int64`;state,var] (SPEC_ALL HT_TD_ENTRY))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[hoare]] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_PREPARE_ACTIVE THEN
  MATCH_MP_TAC HT_TD_PREPARE_STATE THEN
  EXISTS_TAC `root:int64` THEN ASM_REWRITE_TAC[]);;
