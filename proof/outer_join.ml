(* Combine the checked frame, EOF route and ordinary dispatcher.
   The remaining premise concerns only the special record paths. *)
needs "../../proof/outer_sides.ml";;

let ht_outer_active = new_definition
 `ht_outer_active a bs state_ok u input st s <=>
    ht_outer_suffix a bs u input /\ state_ok u input st s`;;

let ht_outer_next = new_definition
 `ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole v (c:byte) xs more st s <=>
    (ht_drive_out pc (word_sub stack (word 24)) (word 0) s /\ ht_drive_saved stack ra b x y s) \/
    (?tail st'. ht_ax_tail (val c) xs more tail /\
      ht_outer_resume (ht_ax_cursor (val c) xs v) tail pc (word_sub stack (word 24)) (FST layout) s /\
      ht_ax_step (ht_xa_allow axs) (CONS (val c) (MAP val xs)) st = SOME st' /\
      ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (ht_ax_cursor (val c) xs v) tail st' s)`;;

let ht_outer_xcase = new_definition
 `ht_outer_xcase a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole <=>
    !u input c xs more env rest fresh tys tms db ns pending s.
      ht_outer_suffix a bs u input /\ val c = 88 /\
      ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
      eventually x86 (ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) c xs more
       (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_NEXT_SUFFIX = prove
 (`!a bs u input c xs more tail.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_ax_tail (val c) xs more tail ==>
    ht_outer_suffix a bs (ht_ax_cursor (val c) xs (word_add u (word(2 + LENGTH xs)))) tail`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_tail;ht_ax_cursor] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`more:byte list`;`word 116:byte`] THEN
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[]);;

let ht_outer_next_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal /\
    ht_outer_xcase a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole /\
    ht_outer_suffix a bs u input /\ ht_ledger (ht_xa_allow axs) (env,fresh,tys,tms,db,ns,pending) /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_outer_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s /\
    ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u input (env,fresh,tys,tms,db,ns,pending) s ==>
    eventually x86 (ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) c xs more
       (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_NEXT = prove
 (ht_outer_next_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`] in
  let fields = [`env:(string#term)list`;`fresh:bool`] @ striplist dest_pair ht_outer_st in
  ASM_CASES_TAC `val(c:byte) = 88` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_state] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_outer_state`)) THEN
    (let rowfields = hd fields :: `rest:(string#term option)list` :: tl fields in
    MP_TAC(SPECL ((tl(tl ht_outer_params)) @ rowfields @ row) HT_OUTER_DISPATCH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PART THEN
      MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC(SPECL (row @ rowfields @ [`t:x86state`])
      (REWRITE_RULE[ht_outer_xcase] h))) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(c:byte) = 88`]) THEN
    ASM_REWRITE_TAC[ht_outer_arrived;ASSUME `val(c:byte) = 88`]);
    MP_TAC(SPECL (ht_outer_args @ row @ fields @ [`s:x86state`]) HT_OUTER_HANDLE) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
    X_GEN_TAC `t:x86state` THEN ASM_REWRITE_TAC[ht_outer_after;ht_outer_next;ht_ax_tail;ht_ax_cursor] THEN
    MESON_TAC[]]);;

let ht_outer_join_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal /\
    ht_outer_xcase a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole ==>
    ht_outer_contract (ht_xa_allow axs) pc (word_sub stack (word 24)) (FST layout)
      (ht_outer_active a bs (ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole)) (ht_drive_saved stack ra b x y) (whole,[],goal)`;;

let HT_OUTER_JOIN = prove
 (ht_outer_join_spec,
  let fields = striplist dest_pair (mk_pair(`env:(string#term)list`,mk_pair(`fresh:bool`,ht_outer_st))) in
  let row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`] in
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC h THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP (SPECL ht_outer_args HT_OUTER_FRAME) (CONJUNCT1 h)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "saved") (LABEL_TAC "frame")) THEN
  REWRITE_TAC[ht_outer_contract;ht_outer_active] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "saved" (fun f -> FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP f));
    REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "frame" (fun f ->
      FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP f)) THEN ASM_SIMP_TAC[];
    ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC fields THENL
   [X_GEN_TAC `u:int64` THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL (ht_outer_args @ fields @ [`u:int64`]) HT_OUTER_FINAL) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_ledger]) THEN REWRITE_TAC[ht_policy_live;ht_term_live;hoare] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] THEN
    STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL (ht_outer_args @ row @ fields @ [`s:x86state`]) HT_OUTER_NEXT) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN GEN_TAC THEN REWRITE_TAC[ht_outer_next] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun h -> DISJ1_TAC THEN ACCEPT_TAC h) STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`tail:byte list`;`st':(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_NEXT_SUFFIX THEN
    MAP_EVERY EXISTS_TAC [`input:byte list`;`more:byte list`] THEN ASM_REWRITE_TAC[]]);;

let ht_outer_checked_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal /\
    ht_outer_xcase a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_ax_check (ht_xa_allow axs) (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_from (ht_xa_allow axs) env [] goal))`;;

let HT_OUTER_CHECKED = prove
 (ht_outer_checked_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let contract = MATCH_MP HT_OUTER_JOIN h in
    let storage = REWRITE_RULE[ht_outer_common;ht_sg_layout;ht_ev_layout;ht_ev_place;ht_suite_layout;
      ht_queue_boot;ht_boot;LET_DEF;LET_END_DEF] (CONJUNCT1 h) in
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common] h) THEN
    MP_TAC (MATCH_MP HT_OUTER_SOUND (CONJ (hd(CONJUNCTS storage)) contract))) THEN
  REWRITE_TAC[hoare] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL (ht_outer_params @ [`whole:(string#term option)list`;`s:x86state`]) HT_OUTER_START) THEN
  ASM_REWRITE_TAC[ht_outer_active] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ht_outer_suffix] THEN EXISTS_TAC `ht_magic` THEN ASM_REWRITE_TAC[ht_magic;LENGTH_APPEND;LENGTH;ARITH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
