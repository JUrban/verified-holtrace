(* The same two input byte strings and witness result as HT_ECHO_MACHINE.
   The caller provides one sparse mapping and six external descriptors.
   The builder sets the table locations, all capacities and initial state. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/reserve_bridge.ml";;

let ht_arena_call = new_definition
 `ht_arena_call pc ip r ra gs bs s <=>
    ?extra l d t f n a ctx cfg ptr ws root pins axs vr vectors.
      rq_native_entry pc r l d t f n gs
        (CONS (ht_echo_edge bs extra) (CONS (ht_sheet val 2 bs) (ht_scale_files (read memory s) ptr ws axs vectors))) s /\
      ht_echo_image (rq_decode_row (word t) (read memory s)) /\
      read RBX s = a /\ read R12 s = word(LENGTH (APPEND (bs:byte list) extra)) /\
      read R13 s = ctx /\ read RBP s = cfg /\ rq_get (read memory s) (r+16) = word ip /\
      ht_reserve_site ip r l d s a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors /\
      ht_reserve_space ((ip+920)+579) (word(r+24)) a (APPEND bs extra) ctx
        (ht_reserve_cap (word(LENGTH (APPEND bs extra)))) ptr ws root pins axs vr vectors`;;

let HT_ARENA_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_arena_call pc ip r ra gs bs) (ht_echo_return r ra gs bs)`,
  REWRITE_TAC[hoare;ht_arena_call] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r+24 < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [rq_native_entry]) THEN
    REWRITE_TAC[rq_layout] THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    let run = REWRITE_RULE[ensures] HT_ECHO_FRONT in
    FIRST_ASSUM (fun prog ->
      let ev = MATCH_MP run (CONJ th prog) in
      let args = snd(strip_comb(concl ev)) in
      MATCH_MP_TAC(MATCH_MP (SPECL [el 2 args;el 1 args;`ht_echo_return r ra gs bs`] HT_SCALE_CONTINUE) ev))) THEN
  X_GEN_TAC `u:x86state` THEN BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ASSUME_TAC(MATCH_MP HT_SCALE_STABLE (CONJ (ASSUME `r+24 < 2 EXP 64`) th)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rq_restored;rq_saved_regs;PAIR_EQ] th))) THEN
  FIRST_ASSUM (fun site ->
    let run = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] HT_RESERVE_RUN) site in
    MATCH_MP_TAC run) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_echo_return];ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?src qs plan. ht_echo_ready gs bs (extra:byte list) ws axs vectors (read RAX u) src qs plan`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ECHO_READY THEN
    MAP_EVERY EXISTS_TAC [`ctx:int64`;`ptr:int64`;`vr:int64`;`w:x86state`;`k:num`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (fun ready ->
      let back = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_RESERVE_BACK) ready in
      FIRST_ASSUM (fun next ->
        let run = MATCH_MP back next in
        FIRST_ASSUM (fun space ->
          let start = MATCH_MP run space in
          FIRST_ASSUM (ACCEPT_TAC o MATCH_MP start))))]);;

let HT_ARENA_GOALS_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_arena_call pc ip r ra gs bs)
      (\u. read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
           (read RAX u = word 0 \/ read RAX u = word 1 /\
            ?n. val(read R12 u) = n+1 /\ ht_requests_proved (MAP val gs) n))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HOARE_POSTCONDITION THEN
  EXISTS_TAC `ht_echo_return r ra gs bs` THEN REWRITE_TAC[HT_ARENA_MACHINE] THEN
  REWRITE_TAC[ht_echo_return] THEN MESON_TAC[HT_ECHO_RESULT]);;
