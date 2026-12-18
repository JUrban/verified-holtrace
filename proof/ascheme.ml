(* The successful path constructs the application and both directions
   of its bijection. No trace slot is allocated for these three types. *)
needs "../../proof/ascheme_call.ml";;

let HT_KNOWN_RESTRICT = prove
 (`!layout prior types old us vs s.
    ht_known types old layout us vs s /\ (!j ty. prior j ty ==> types j ty)
    ==> ht_known prior old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC
   [`names:num->string->bool`;`types':num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_asc_ids = new_definition
 `ht_asc_ids prior ty rep s =
    ht_add_graph
      (ht_add_graph (ht_add_graph prior (val(read R14 s)) ty)
        (val(read R15 s)) (Fun rep ty))
      (val(read RAX s)) (Fun ty rep)`;;

let ht_ascheme_spec =
 `!prior old layout us vs pc stack ra st args mark rt k ts rep.
    ht_asc_site layout pc stack /\ prior (val st) (ht_stamp k) /\ prior (val args) (ht_tyargs ts) /\
    prior (val mark) Ind /\ prior (val rt) rep
    ==> ensures x86
     (\s. ht_asc_state pc stack ra layout 0 st args mark rt s /\ ht_known prior old layout us vs s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read R11 s = st /\
           ht_known (ht_asc_ids prior (ht_tyapp k ts) rep s) old layout us vs s))
     (ht_asc_frame layout stack)`;;

let ht_asc_args name state th =
  let h,args = strip_comb(concl th) in
  if fst(dest_const h) = name && last args = state then args else failwith "ht_asc_args";;

let ht_asc_exit_tac t step =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_asc_state;ht_asc_regs] o
    check (fun h -> can (ht_asc_args "ht_asc_state" t) h)) THEN
  step THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ASC_EXIT) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];MATCH_MP_TAC HT_ASC_TAIL THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[]];;

let ht_asc_bad_tac t offset =
  let th = INST [offset,`off:num`] (SPEC_ALL HT_ASC_BAD) in
  ht_asc_exit_tac t (HT_CHAIN_TAC (REWRITE_RULE[] th));;

let ht_asc_next_tac s t move x y =
  FIRST_ASSUM (fun live ->
    let args = ht_asc_args "ht_asc_state" s live in
    let m = SPECL (map (fun i -> el i args) [0;1;5;6;7;8]) move in
    let vs = snd(strip_comb(snd(dest_imp(concl m)))) in
    FIRST_ASSUM (fun known ->
      let prior = hd(ht_asc_args "ht_known" s known) in
      let call = SPECL ([prior;`old:num->term->bool`;ht_chn_layout;`us:type list`;`vs:term list`;
        `pc:num`;`stack:int64`;`ra:int64`] @ tl(tl vs) @ [x;y]) HT_ASC_CALL in
      MP_TAC call THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[ht_add_graph] THEN MATCH_MP_TAC m THEN ASM_REWRITE_TAC[];
        DISCH_THEN HT_CHAIN_TAC])) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC t THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) ASSUME_TAC) THEN
  (if s = `s:x86state` then ALL_TAC else
    SUBGOAL_THEN (vsubst [t,`t:x86state`] `ht_asc_frame layout stack s t`) ASSUME_TAC THENL
     [MATCH_MP_TAC HT_ASC_TRANS THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[];ALL_TAC]);;

let ht_asc_test_tac t off =
  ASM_CASES_TAC (vsubst [t,`t:x86state`] `read RAX t = word 0`) THEN
  ASM_REWRITE_TAC[] THENL [ht_asc_bad_tac t off;DISCH_TAC];;

let HT_ASCHEME_MACHINE = prove
 (ht_ascheme_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_site]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_asc_next_tac `s:x86state` `s1:x86state` HT_ASC_FIRST `ht_stamp k` `ht_tyargs ts` THEN
  ht_asc_test_tac `s1:x86state` `14` THEN
  ht_asc_next_tac `s1:x86state` `s2:x86state` HT_ASC_SECOND `Ind` `Fun (ht_stamp k) (ht_tyargs ts)` THEN
  ht_asc_test_tac `s2:x86state` `27` THEN
  ht_asc_next_tac `s2:x86state` `s3:x86state` HT_ASC_THIRD `rep:type` `Fun Ind (Fun (ht_stamp k) (ht_tyargs ts))` THEN
  ht_asc_test_tac `s3:x86state` `43` THEN
  ht_asc_next_tac `s3:x86state` `s4:x86state` HT_ASC_FOURTH `Fun Ind (Fun (ht_stamp k) (ht_tyargs ts))` `rep:type` THEN
  DISCH_TAC THEN ht_asc_exit_tac `s4:x86state` (HT_CHAIN_TAC(SPEC_ALL HT_ASC_RET)) THEN
  ASM_CASES_TAC `read RAX s4 = word 0` THEN ASM_REWRITE_TAC[ht_asc_ids;ht_tyapp] THEN
  MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun h -> MATCH_MP_TAC HT_KNOWN_RESTRICT THEN
      EXISTS_TAC (hd(snd(strip_comb(concl h)))) THEN CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC]) THEN
  REWRITE_TAC[ht_add_graph] THEN MESON_TAC[]);;
