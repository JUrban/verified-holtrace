(* The only semantic inputs are the two byte lists. The caller arranges
   memory for the two passes, including arbitrary candidate words shared
   by the two readers. Neither a statement nor a decoded task occurs in
   the precondition. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/scale_layout.ml";;
needs "../../proof/request_answer.ml";;

let ht_scale_call = new_definition
 `ht_scale_call pc ip r ra gs bs s <=>
    ?l d t f n a layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
     ht_scale_entry pc ip r l d t f n gs bs a (FST layout) ra ptr ws axs vr vectors s /\
     ht_scale_layout a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl /\
     (!v. ht_scale_fixed r l d s v ==>
       ht_scale_store a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
         lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v)`;;

let ht_scale_return = new_definition
 `ht_scale_return r ra gs bs u <=>
    read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
    (read RAX u = word 0 \/ read RAX u = word 1 /\
       ?n. val(read R12 u) = n+1 /\
           ht_scale_result (MAP val (gs:byte list)) (MAP val (bs:byte list)) n)`;;

let HT_SCALE_FINISH = prove
 (`!gs bs ws axs vectors code src qs g plan r ra a ctx u.
    ht_scale_ready gs ws axs vectors code src qs g plan /\
    ht_drive_return (word(r+24)) ra a code ctx (read RAX u) u /\
    (read RAX u = word 0 \/ read RAX u = word 1 /\
      ?ds. ht_task_check (ht_task_make(g,ht_flt_axioms,plan)) (MAP val bs) = SOME ds /\
           ht_task_result (ht_task_make(g,ht_flt_axioms,plan)) (MAP ht_translate ds))
    ==> ht_scale_return r ra gs bs u`,
  REWRITE_TAC[ht_scale_ready;ht_drive_return;ht_scale_return] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `LENGTH(qs:term list)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SCALE_SOUND THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`g:term`;`plan:ht_entry list`;`ds:ht_entry list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_SCALE_BACK = prove
 (`!gs src qs g plan code a bs ip r layout cells ends room limit pool arena count lb lc lh ids
       ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v.
    ht_scale_ready gs ws axs vectors code src qs g plan /\
    ht_scale_next ip r a bs (FST layout) code v /\
    ht_scale_layout a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl /\
    ht_scale_store a bs (ip+579) (word(r+24)) layout cells ends room limit pool arena count
       lb lc lh ids ra ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl v
    ==> eventually x86 (ht_scale_return r ra gs bs) v`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let ready,next,space,store = match CONJUNCTS th with
      | [a;b;c;d] -> a,b,c,d | _ -> failwith "scale backend premises" in
    let site = MATCH_MP HT_SCALE_LAYOUT (CONJ ready space) in
    let entry = MATCH_MP HT_SCALE_START (CONJ ready (CONJ next store)) in
    let run = REWRITE_RULE[hoare] (MATCH_MP HT_START_TASK_MACHINE site) in
    let ev = MATCH_MP run entry in
    let post = el 1 (snd(strip_comb(concl ev))) in
    MATCH_MP_TAC (MATCH_MP
      (SPECL [`v:x86state`;post;`ht_scale_return r ra gs bs`] HT_SCALE_CONTINUE) ev) THEN
    X_GEN_TAC `u:x86state` THEN BETA_TAC THEN DISCH_THEN (fun result ->
      MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
      ACCEPT_TAC (MATCH_MP HT_SCALE_FINISH (CONJ ready result)))));;

let HT_SCALE_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_scale_call pc ip r ra gs bs) (ht_scale_return r ra gs bs)`,
  REWRITE_TAC[hoare;ht_scale_call] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    if fst(strip_comb(concl th)) <> `ht_scale_entry` then failwith "scale entry" else
    let bridge = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] HT_SCALE_BRIDGE) th in
    MATCH_MP_TAC bridge) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_scale_return];
    REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
      match CONJUNCTS th with
      | [fixed;next;ready] ->
          FIRST_ASSUM (fun store ->
            let kept = MATCH_MP store fixed in
            FIRST_ASSUM (fun layout ->
              ACCEPT_TAC (MATCH_MP HT_SCALE_BACK
                (CONJ ready (CONJ next (CONJ layout kept))))))
      | _ -> failwith "scale transfer premises")]);;

let HT_SCALE_RESULT = prove
 (`!gs bs n. ht_scale_result gs bs n ==> ht_requests_proved gs n`,
  REWRITE_TAC[ht_scale_result;ht_requests_proved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* Same logical postcondition as HT_GOALS_MACHINE. The streaming engine
   has a one-bit verdict in RAX, so R12 carries the count plus one. *)
let HT_STREAM_GOALS_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_scale_call pc ip r ra gs bs)
      (\u. read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
           (read RAX u = word 0 \/ read RAX u = word 1 /\
            ?n. val(read R12 u) = n+1 /\ ht_requests_proved (MAP val gs) n))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HOARE_POSTCONDITION THEN
  EXISTS_TAC `ht_scale_return r ra gs bs` THEN REWRITE_TAC[HT_SCALE_MACHINE] THEN
  REWRITE_TAC[ht_scale_return] THEN MESON_TAC[HT_SCALE_RESULT]);;
