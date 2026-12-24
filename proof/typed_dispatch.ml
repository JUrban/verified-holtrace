(* The hook calls the typed gate for a monitored claim, otherwise it
   transfers control directly. Both paths use the original loop frame. *)
needs "../../proof/typed_state.ml";;
needs "../../proof/anchor_finish.ml";;

let ht_td_hook_frame = new_definition
 `ht_td_hook_frame stack =
    MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 16))]`;;

let HT_TD_HOOK_SKIP = prove
 (`!stack. ht_tg_step subsumed ht_td_hook_frame stack`,
  REWRITE_TAC[ht_tg_step;ht_td_hook_frame;SOME_FLAGS] THEN GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_TD_HOOK_PUSH = prove
 (`!stack. (ht_tg_step ,, ht_an_push (word_sub stack (word 8))) subsumed ht_td_hook_frame stack`,
  REWRITE_TAC[ht_tg_step;ht_an_push;ht_td_hook_frame;SOME_FLAGS;
    WORD_RULE `word_sub (word_sub x (word 8)) (word 8):int64 = word_sub x (word 16)`] THEN
  GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_TD_HOOK_FRAME = prove
 (`!stack. ht_td_hook_frame stack subsumed ht_drive_frame stack`,
  REWRITE_TAC[ht_td_hook_frame;ht_drive_frame;SOME_FLAGS] THEN GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let ht_td_sp = new_definition
 `ht_td_sp watch stack = word_sub stack (word(if watch then 16 else 8)):int64`;;

let ht_td_ra = new_definition
 `ht_td_ra watch pc = word(pc + (if watch then 25779 else 54)):int64`;;

let ht_td_hook_spec =
 `!pc stack ctx tag fresh left.
    nonoverlapping (word(pc+25720),147) (word_sub stack (word 16),8) ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          read RIP s = word(pc+25737) /\ read RSP s = word_sub stack (word 8) /\
          read RBX s = ctx /\ read RDX s = tag /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left)
     (\s. read RIP s = word(pc+18763) /\
          read RSP s = ht_td_sp (ht_an_watch tag fresh left) stack /\
          (ht_an_watch tag fresh left ==>
           read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+25779)))
     (ht_td_hook_frame stack)`;;

let HT_TD_HOOK = prove
 (ht_td_hook_spec,
  let down = WORD_RULE `word_sub (word(pc+25720)) (word 6957):int64 = word(pc+18763)` in
  let slot = WORD_RULE `word_sub (word_sub x (word 8)) (word 8):int64 = word_sub x (word 16)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_td_sp] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(REWRITE_RULE[down;GSYM ADD_ASSOC;ARITH]
    (INST [`pc+25720`,`pc:num`] (SPEC_ALL HT_AN_ROUTE))) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_TD_HOOK_SKIP)) THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(REWRITE_RULE[slot;down;GSYM ADD_ASSOC;ARITH] (SPECL
    [`pc+25720`;`word_sub stack (word 8):int64`] HT_AN_CALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_TD_HOOK_PUSH)) THEN
  REWRITE_TAC[seq] THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_TD_HOOK_KEEP = prove
 (`!stack s t. ht_td_hook_frame stack s t ==>
    ht_drive_frame stack s t /\
    ht_protected [(word_sub stack (word 16),8)] s t /\
    read RBX t = read RBX s /\ read RCX t = read RCX s /\ read RDX t = read RDX s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s`,
  GEN_TAC THEN REWRITE_TAC[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;FORALL_AND_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM subsumed;ETA_AX;HT_TD_HOOK_FRAME];
    REWRITE_TAC[ht_td_hook_frame] THEN HT_PROTECT_TAC;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_td_hook_frame] THEN HT_READ_FRAME_TAC);;

let ht_td_hook_room = new_definition
 `ht_td_hook_room pc stack ctx a xs more <=>
    ALL (\r. nonoverlapping r (word_sub stack (word 16),8))
      [(word(pc+25720),147);(word_sub stack (word 8),8);(word_add ctx (word 392),8);
       (word_add ctx (word 504),8);(word_add a (word 1),LENGTH(xs:byte list));
       (word_add a (word(2 + LENGTH xs)),LENGTH(more:byte list))]`;;

let HT_TD_HOOK_ROOM = prove
 (`!pc stack ctx a bs c xs more.
    ht_td_space stack ctx pc /\ ht_drive_region a bs pc (word_sub stack (word 24)) /\
    ht_take_record bs = SOME(c,xs,more)
    ==> ht_td_hook_room pc (word_sub stack (word 24)) ctx a xs more`,
  REWRITE_TAC[ht_td_space;ht_drive_region;HT_TAKE_RECORD;HT_TAKE_LINE;ht_td_hook_room;ALL;SPEC `25720` (SPEC `pc:num` WORD_ADD)] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

needs "../../proof/late_code.ml";;

(* The slow branch enters the existing declaration hook. Neither
   fast tag can publish a definition or advance the task cursor. *)
let ht_late_hook_spec =
 `!pc stack ctx k fresh left.
    k < 256 /\ nonoverlapping (word(pc+25720),147) (word_sub stack (word 16),8) ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          bytes_loaded s (word(pc+191)) ht_late_mc /\
          read RIP s = word(pc+191) /\ read RSP s = word_sub stack (word 8) /\
          read RBX s = ctx /\ read RDX s = word k /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left)
     (\s. ht_late_at pc k fresh s /\
          read RSP s = ht_td_sp (ht_an_watch (word k) fresh left) stack /\
          (ht_an_watch (word k) fresh left ==>
           read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+25779)))
     (ht_td_hook_frame stack)`;;

let HT_LATE_HOOK_FRAME = prove
 (`!stack. (ht_tg_step ,, ht_td_hook_frame stack) subsumed ht_td_hook_frame stack`,
  REWRITE_TAC[ht_tg_step;ht_td_hook_frame;SOME_FLAGS] THEN GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_LATE_HOOK = prove
 (ht_late_hook_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_late_at] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM ADD_ASSOC;ARITH] (SPECL
    [`pc+191`;`ctx:int64`;`k:num`;`fresh:int64`] HT_LATE_PROBE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `ht_late_hit k fresh` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ht_og_now THEN
    SUBGOAL_THEN `~ht_an_watch (word k) fresh left` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_late_hit k fresh` THEN REWRITE_TAC[ht_late_hit;ht_an_watch] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0;ARITH] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
    ASM_REWRITE_TAC[ht_td_sp] THEN
    MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_TD_HOOK_SKIP)) THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`word k:int64`;`fresh:int64`;`left:int64`] HT_TD_HOOK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_LATE_HOOK_FRAME)) THEN
  REWRITE_TAC[seq] THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_LATE_CODE = BYTES_LOADED_SUBPROGRAM_RULE ht_typeddrive_mc ht_late_mc 191;;

let ht_td_landing = new_definition
 `ht_td_landing pc stack ctx a c xs more watch s <=>
    ht_late_at pc (val(c:byte)) (read (memory :> bytes64 (word_add ctx (word 392))) s) s /\ read RSP s = ht_td_sp watch stack /\
    read (memory :> bytes64 (ht_td_sp watch stack)) s = ht_td_ra watch pc /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word(val(c:byte)) /\
    read RDI s = word_add a (word 1) /\ read RSI s = word(LENGTH xs) /\
    ht_input s (word_add a (word 1)) xs /\
    read R12 s = word_add a (word(2 + LENGTH xs)) /\ read R13 s = word(LENGTH more) /\
    ht_input s (word_add a (word(2 + LENGTH xs))) more /\
    (watch <=> ht_an_watch (word(val c))
        (read (memory :> bytes64 (word_add ctx (word 392))) s)
        (read (memory :> bytes64 (word_add ctx (word 504))) s))`;;

let ht_td_dispatch_spec =
 `!pc stack ctx a c xs more.
    ht_td_hook_room pc stack ctx a xs more ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          ht_td_route a pc stack ctx (SOME(c,xs,more)) s)
     (\s. ?watch. ht_td_landing pc stack ctx a c xs more watch s)
     (ht_drive_frame stack)`;;

let HT_TD_DISPATCH = prove
 (ht_td_dispatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_td_hook_room;ALL;ht_td_route;ht_td_call;FST;SND;
    ARITH_RULE `~(54=77)`] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let fresh = `read (memory :> bytes64 (word_add ctx (word 392))) s` in
  let left = `read (memory :> bytes64 (word_add ctx (word 504))) s` in
  let tag = `word(val(c:byte)):int64` in
  let watch = list_mk_comb (`ht_an_watch`,[tag;fresh;left]) in
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`val(c:byte)`;fresh;left] HT_LATE_HOOK) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_LATE_CODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_HOOK_KEEP) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC watch THEN
  let writes = `[(word_sub stack (word 16):int64,8)]` in
  MAP_EVERY (fun q -> MP_TAC(SPECL [writes;`s:x86state`;`t:x86state`;q;
    vsubst [q,`q:int64`] `read (memory :> bytes64 q) s`] HT_WORD_FRAME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_TAC])
    [`word_sub stack (word 8):int64`;`word_add ctx (word 392):int64`;`word_add ctx (word 504):int64`] THEN
  ASM_REWRITE_TAC[ht_td_landing] THEN REPEAT CONJ_TAC THENL
   [ASM_CASES_TAC watch THEN ASM_SIMP_TAC[ht_td_sp;ht_td_ra];
    ALL_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [writes;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL]);;

let ht_td_after = new_definition
 `ht_td_after job pc stack ctx state_ok keep a c xs more st s <=>
    (ht_td_out pc stack (word 0) s /\ keep s) \/
    (?tail st'. ht_ax_tail (val (c:byte)) xs more tail /\
       ht_td_resume (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail pc stack ctx s /\
       ht_td_step (ht_task_policy job) (CONS (val c) (MAP val xs)) st = SOME st' /\
       state_ok (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail st' s)`;;

let ht_td_handlers = new_definition
 `ht_td_handlers job pc stack ctx state_ok keep <=>
    !st bs a c xs more watch s.
      ht_full_live (ht_task_policy job) st /\ ht_drive_region a bs pc stack /\
      ht_take_record bs = SOME(c,xs,more) /\
      ht_td_landing pc stack ctx a c xs more watch s /\ state_ok a bs st s ==>
      eventually x86 (ht_td_after job pc stack ctx state_ok keep a c xs more st) s`;;

let HT_TD_HANDLE = prove
 (`!pc stack ctx run extra keep.
    ht_td_space stack ctx pc /\
    ht_export_contract T pc (word_sub stack (word 24)) ctx run keep ([],(ht_task_goal job)) /\
    ht_td_handlers job pc (word_sub stack (word 24)) ctx (ht_td_state job pc stack ctx run extra) keep
    ==> ht_td_rows (ht_task_policy job) pc (word_sub stack (word 24)) ctx
          (ht_td_state job pc stack ctx run extra) keep`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_export_contract;ht_td_handlers] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "frame" o CONJUNCT1 o CONJUNCT2) (LABEL_TAC "handlers"))) THEN
  REWRITE_TAC[ht_td_rows;FORALL_PAIR_THM;hoare] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_state]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_fields;ht_td_eof_inputs] o MATCH_MP HT_TD_NOW) THEN
  MP_TAC(SPECL [`pc:num`;`word_sub stack (word 24):int64`;`ctx:int64`;`a:int64`;
    `c:byte`;`xs:byte list`;`rest:byte list`] HT_TD_DISPATCH) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_TD_HOOK_ROOM THEN EXISTS_TAC `bs:byte list` THEN EXISTS_TAC `c:byte` THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  USE_THEN "frame" (fun f -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP f)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_FRAME) THEN
  REWRITE_TAC[GSYM ht_td_after;ETA_AX] THEN USE_THEN "handlers" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`bs:byte list`;`watch:bool`] THEN
  ASM_SIMP_TAC[ht_td_state] THEN MATCH_MP_TAC HT_TD_GUARD_KEEP THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_td_gate_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws root pins extra.
    ht_drive_mc = ht_typeddrive_mc /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    ht_sg_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_td_space stack (FST layout) (pc+114) /\ MAP val ws = ht_expected_term (ht_task_goal job) /\
    ht_td_handlers job (pc+114) (word_sub stack (word 24)) (FST layout)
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

let HT_TD_GATE = prove
 (ht_td_gate_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL HT_TD_RECORDS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_HANDLE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OUTER_ACTIVE THEN MATCH_MP_TAC HT_TD_RUN_CONTRACT THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[]);;
