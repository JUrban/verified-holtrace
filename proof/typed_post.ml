(* Rejecting a record requires no invariant for the mutable stores.
   A successful return must pass the post-dispatch binder checks before
   the logical step may be used. *)
needs "../../proof/typed_dispatch.ml";;
needs "../../proof/handler_post.ml";;

let ht_td_failed = new_definition
 `ht_td_failed pc stack s <=>
    bytes_loaded s (word pc) ht_typeddrive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read RIP s = word(pc+54) /\ read RSP s = stack /\ read RAX s = word 0`;;

let HT_TD_STOP = prove
 (`!pc stack. ensures x86 (ht_td_failed pc stack)
         (ht_td_out pc stack (word 0)) (\s t. read memory t = read memory s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_td_failed] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC (SPEC `pc:num` HT_TD_JUMP) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_OUTER_JUMP_FRAME)) THEN
  HT_CHAIN_TAC(SPEC `pc+15185` HT_OG_STOP) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;ARITH_RULE `(pc+15185)+5=pc+15190`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_og_post_out;HT_OG_OFFSET] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_OG_SAVED) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_td_out;bytes_loaded;READ_COMPONENT_COMPOSE]);;

let HT_TD_REJECT = prove
 (`!pc stack ctx state_ok a c xs more st ra b x y s.
    ht_td_failed pc (word_sub stack (word 24)) s /\ ht_drive_saved stack ra b x y s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx state_ok
        (ht_drive_saved stack ra b x y) a c xs more st) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`word_sub stack (word 24):int64`] HT_TD_STOP) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_td_after;ht_drive_saved;READ_COMPONENT_COMPOSE]);;

let ht_td_same = new_definition
 `ht_td_same run <=>
    !a bs st s t:x86state. read memory t = read memory s /\ run (a:int64) (bs:byte list) st s
                 ==> run a bs st t`;;

let HT_TD_SAME_STATE = prove
 (`!run pc stack ctx extra.
    ht_td_same run ==> ht_td_same (ht_td_state job pc stack ctx run extra)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_same] THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_state] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; MATCH_MP_TAC HT_TD_GUARD_KEEP] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]);;

let ht_td_accept_spec =
 `!pc stack ctx state_ok a c xs more st ra b x y s tail post z.
    ht_drive_mc = ht_typeddrive_mc /\ ht_td_same state_ok /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_ax_tail (val c) xs more tail /\
    ht_drive_resume (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail
       pc (word_sub stack (word 24)) ctx z s /\ ht_drive_saved stack ra b x y s /\
    (~(z = word 0) ==> ht_og_need (val c) ctx post s /\
      read (memory :> bytes64 (word_add ctx (word 400))) s = word(val c)) /\
    (~(z = word 0) /\ ht_overlay_filter (val c) post ==>
      ?st'. ht_td_step (ht_task_policy job) (CONS (val c) (MAP val xs)) st = SOME st' /\
            state_ok (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail st' s)
    ==> eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx state_ok
        (ht_drive_saved stack ra b x y) a c xs more st) s`;;

let HT_TD_POST_ACCEPT = prove
 (ht_td_accept_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "code") STRIP_ASSUME_TAC) THEN
  let v = `ht_ax_cursor (val(c:byte)) xs (word_add a (word(2 + LENGTH(xs:byte list))))` in
  MP_TAC(SPECL [v;`tail:byte list`;`pc:num`;`word_sub stack (word 24):int64`;`ctx:int64`;
    `val(c:byte)`;`post:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
    `z:int64`] HT_OUTER_POST) THEN
  ANTS_TAC THENL [MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_td_after] THENL
   [DISJ1_TAC THEN USE_THEN "code" (fun h -> RULE_ASSUM_TAC
      (REWRITE_RULE[ht_drive_out;h;ht_drive_saved;READ_COMPONENT_COMPOSE])) THEN
    ASM_REWRITE_TAC[ht_td_out;ht_drive_saved;READ_COMPONENT_COMPOSE];
    DISJ2_TAC THEN FIRST_X_ASSUM (fun h -> if is_imp(concl h) && is_exists(snd(dest_imp(concl h)))
       then MP_TAC h else failwith "step") THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`tail:byte list`;
       `st':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "code" (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[ht_outer_resume;h])) THEN
      ASM_REWRITE_TAC[ht_td_resume];
      FIRST_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [ht_td_same]) THEN
      EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]]);;

let ht_td_bad = new_definition
 `ht_td_bad pc stack watch s <=>
    bytes_loaded s (word pc) ht_typeddrive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read RIP s = ht_td_ra watch pc /\ read RSP s = word_add (ht_td_sp watch stack) (word 8) /\
    read RAX s = word 0 /\
    (watch ==> bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
       read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54))`;;

let HT_TD_BAD = prove
 (`!pc stack ctx state_ok a c xs more st ra b x y s watch.
    ht_td_bad pc (word_sub stack (word 24)) watch s /\ ht_drive_saved stack ra b x y s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) ctx state_ok
        (ht_drive_saved stack ra b x y) a c xs more st) s`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `watch:bool` THEN
  REWRITE_TAC[ht_td_bad;ht_td_sp;ht_td_ra;
    WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
    WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`] THEN STRIP_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_TD_REJECT THEN ASM_REWRITE_TAC[ht_td_failed]] THEN
  HT_CHAIN_TAC(REWRITE_RULE[ARITH_RULE `(pc+25720)+74=pc+25794`;
    WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`]
    (SPECL [`pc+25720`;`word_sub (word_sub stack (word 24)) (word 8):int64`;
      `word(pc+54):int64`] HT_AN_FAIL)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME)) THEN
  MATCH_MP_TAC HT_TD_REJECT THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_td_failed;ht_drive_saved;bytes_loaded;READ_COMPONENT_COMPOSE]);;
