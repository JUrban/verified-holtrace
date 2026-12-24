(* The auxiliary bytes, including every claim address in them, are
   existential. The caller supplies no logical premise. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/scale_layout.ml";;
needs "../../proof/echo_bridge.ml";;

let HT_ECHO_LAYOUT = prove
 (`!gs bs0 extra src qs plan code a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_echo_ready gs bs0 (extra:byte list) ws axs vectors code src qs plan /\
    ht_scale_layout a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> ht_start_layout (ht_task_make(ht_echo_goal,ht_flt_axioms,plan))
       a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_ready;ht_echo_guard] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP HT_PROBE_DATA) THEN
  ASM_REWRITE_TAC[ht_scale_layout;ht_start_layout;ht_task_layout;ht_scale_spaces;
     ht_td_config;ht_scale_config;ht_scale_a_space;ht_td_a_space;ht_task_vectors]);;

let HT_ECHO_START = prove
 (`!gs bs0 extra src qs plan code a bs ip r layout cells ends room limit pool arena count lb lc lh ids
       ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u.
    ht_echo_ready gs bs0 (extra:byte list) ws axs vectors code src qs plan /\
    ht_scale_next ip r a bs (FST layout) code u /\
    ht_scale_store a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u
    ==> ht_start_entry (ht_task_make(ht_echo_goal,ht_flt_axioms,plan))
       a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count lb lc lh ids
       ra a code (FST layout) ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_ready;ht_echo_guard;ht_scale_next] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP HT_PROBE_DATA) THEN
  FIRST_ASSUM (ASSUME_TAC o SYM o REWRITE_RULE[HT_TD_WORDS_LENGTH] o
    AP_TERM `LENGTH:(num list)list->num` o
    check (fun th -> is_eq(concl th) && fst(strip_comb(lhs(concl th))) = `ht_td_words`)) THEN
  ASM_REWRITE_TAC[ht_scale_store;ht_start_entry;ht_scale_buffers;ht_start_args;
     ht_scale_catalog;ht_start_catalog;ht_task_vectors;ht_start_pointers] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let ht_echo_call = new_definition
 `ht_echo_call pc ip r ra gs bs s <=>
    ?extra l d t f n a layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
     ht_echo_entry pc ip r l d t f n gs bs extra a (FST layout) ra ptr ws axs vr vectors s /\
     ht_scale_layout a (APPEND bs extra) (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl /\
     (!v. ht_scale_fixed r l d s v ==>
       ht_scale_store a (APPEND bs extra) (ip+579) (word(r+24)) layout cells ends room limit pool arena count
         lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v)`;;

let ht_echo_return = new_definition
 `ht_echo_return r ra gs bs u <=>
    read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
    (read RAX u = word 0 \/ read RAX u = word 1 /\
       ?n. val(read R12 u) = n+1 /\
           ht_echo_result (MAP val (gs:byte list)) (MAP val (bs:byte list)) n)`;;

let HT_ECHO_FINISH = prove
 (`!gs bs extra ws axs vectors code src qs plan r ra a ctx u.
    ht_echo_ready gs bs extra ws axs vectors code src qs plan /\
    ht_drive_return (word(r+24)) ra a code ctx (read RAX u) u /\
    (read RAX u = word 0 \/ read RAX u = word 1 /\
      ?ds. ht_task_check (ht_task_make(ht_echo_goal,ht_flt_axioms,plan)) (MAP val (APPEND bs extra)) = SOME ds /\
           ht_task_result (ht_task_make(ht_echo_goal,ht_flt_axioms,plan)) (MAP ht_translate ds))
    ==> ht_echo_return r ra gs bs u`,
  REWRITE_TAC[ht_echo_ready;ht_drive_return;ht_echo_return;MAP_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `LENGTH(qs:term list)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_ECHO_SOUND THEN
  MAP_EVERY EXISTS_TAC [`MAP val (extra:byte list)`;`src:ht_entry list`;`plan:ht_entry list`;`ds:ht_entry list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_ECHO_BACK = prove
 (`!gs extra src qs plan code a bs ip r layout cells ends room limit pool arena count lb lc lh ids
       ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v.
    ht_echo_ready gs bs extra ws axs vectors code src qs plan /\
    ht_scale_next ip r a (APPEND bs extra) (FST layout) code v /\
    ht_scale_layout a (APPEND bs extra) (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl /\
    ht_scale_store a (APPEND bs extra) (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v
    ==> eventually x86 (ht_echo_return r ra gs bs) v`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let ready,next,space,store = match CONJUNCTS th with
      | [a;b;c;d] -> a,b,c,d | _ -> failwith "echo backend premises" in
    let site = MATCH_MP HT_ECHO_LAYOUT (CONJ ready space) in
    let entry = MATCH_MP HT_ECHO_START (CONJ ready (CONJ next store)) in
    let run = REWRITE_RULE[hoare] (MATCH_MP HT_START_TASK_MACHINE site) in
    let ev = MATCH_MP run entry in
    let post = el 1 (snd(strip_comb(concl ev))) in
    MATCH_MP_TAC (MATCH_MP
      (SPECL [`v:x86state`;post;`ht_echo_return r ra gs bs`] HT_SCALE_CONTINUE) ev) THEN
    X_GEN_TAC `u:x86state` THEN BETA_TAC THEN DISCH_THEN (fun result ->
      MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
      ACCEPT_TAC (MATCH_MP HT_ECHO_FINISH (CONJ ready result)))));;

let HT_ECHO_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_echo_call pc ip r ra gs bs) (ht_echo_return r ra gs bs)`,
  REWRITE_TAC[hoare;ht_echo_call] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    if fst(strip_comb(concl th)) <> `ht_echo_entry` then failwith "echo entry" else
    let bridge = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] HT_ECHO_BRIDGE) th in
    MATCH_MP_TAC bridge) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_echo_return];
    REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
      match CONJUNCTS th with
      | [fixed;next;ready] ->
          FIRST_ASSUM (fun store ->
            let kept = MATCH_MP store fixed in
            FIRST_ASSUM (fun layout ->
              ACCEPT_TAC (MATCH_MP HT_ECHO_BACK
                (CONJ ready (CONJ next (CONJ layout kept))))))
      | _ -> failwith "echo transfer premises")]);;

(* Same logical postcondition as HT_GOALS_MACHINE. The streaming engine
   has a one-bit verdict in RAX, so R12 carries the count plus one. *)
let HT_MANY_GOALS_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_echo_call pc ip r ra gs bs)
      (\u. read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
           (read RAX u = word 0 \/ read RAX u = word 1 /\
            ?n. val(read R12 u) = n+1 /\ ht_requests_proved (MAP val gs) n))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HOARE_POSTCONDITION THEN
  EXISTS_TAC `ht_echo_return r ra gs bs` THEN REWRITE_TAC[HT_ECHO_MACHINE] THEN
  REWRITE_TAC[ht_echo_return] THEN MESON_TAC[HT_ECHO_RESULT]);;
