(* Two entry layouts and two instruction tables. An untrusted caller can
   choose either route. Both return to ra, both read the original goal
   and proof file bytes and both establish ht_requests_proved. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/deck_entry.ml";;
needs "../../proof/rq_machine.ml";;

let ht_goals_entry = new_definition
 `ht_goals_entry stream pc r ra gs files s <=>
    if stream then
      ?ip bs. files = [bs] /\ ht_deck_entry pc ip r ra gs bs s
    else
      ?l d t f n. ht_request_call pc r l d t f n gs files s /\
                  rq_get (read memory s) (r+16) = ra`;;

let ht_goals_return = new_definition
 `ht_goals_return stream r ra gs u <=>
    read RIP u = ra /\
    read RSP u = (if stream then word_add (word(r+24)) (word 8) else word(r+24)) /\
    (read RAX u = word 0 \/
       ?n. val(if stream then read R12 u else read RAX u) = n+1 /\
           ht_requests_proved (MAP val (gs:byte list)) n)`;;

let HT_GENERAL_GOALS = prove
 (`!pc r ra gs files l d t f n s.
    ht_request_call pc r l d t f n gs files s /\ rq_get (read memory s) (r+16) = ra
    ==> eventually x86 (ht_goals_return F r ra gs) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (fun call ->
    let ev = MATCH_MP (REWRITE_RULE[ensures] HT_REQUESTS_SOUND) call in
    let args = snd(strip_comb(concl ev)) in
    MATCH_MP_TAC (MATCH_MP (SPECL [el 2 args;el 1 args;`ht_goals_return F r ra gs`]
       HT_SCALE_CONTINUE) ev)) THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[rq_restored;ht_goals_return] THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_goals_return] THEN
  ASM_CASES_TAC `read RAX u = word 0` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `val(read RAX u) - 1` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `read RAX u` VAL_EQ_0) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HT_GOALS_CHECKER = prove
 (`!stream pc r ra gs files.
    hoare x86 (ht_goals_entry stream pc r ra gs files)
              (ht_goals_return stream r ra gs)`,
  GEN_TAC THEN BOOL_CASES_TAC `stream:bool` THEN
  REWRITE_TAC[hoare;ht_goals_entry] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM (fun h ->
      let ev = MATCH_MP HT_DECK_ENTRY h in
      let args = snd(strip_comb(concl ev)) in
      MATCH_MP_TAC (MATCH_MP (SPECL [el 2 args;el 1 args;`ht_goals_return T r ra gs`]
        HT_SCALE_CONTINUE) ev)) THEN
    X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN
    FIRST_ASSUM (fun pre ->
      let ev = MATCH_MP (REWRITE_RULE[hoare] HT_ARENA_ENTRY_MACHINE) (MATCH_MP HT_MAPPED_ENTRY pre) in
      let args = snd(strip_comb(concl ev)) in
      MATCH_MP_TAC (MATCH_MP (SPECL [el 2 args;el 1 args;`ht_goals_return T r ra gs`]
        HT_SCALE_CONTINUE) ev)) THEN
    X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    UNDISCH_TAC `ht_echo_return r ra gs bs u` THEN
    REWRITE_TAC[ht_echo_return;ht_goals_return] THEN MESON_TAC[HT_ECHO_RESULT];
    FIRST_ASSUM (fun call -> FIRST_ASSUM (fun ra ->
      ACCEPT_TAC (MATCH_MP HT_GENERAL_GOALS (CONJ call ra))))]);;
