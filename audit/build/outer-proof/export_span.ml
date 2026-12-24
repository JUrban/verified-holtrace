(* The name array and label dictionary cannot alias any unread input.
   The same condition on every suffix follows from the one at entry. *)
needs "../outer-proof/export_inner.ml";;

let ht_ev_restrict = new_definition
 `ht_ev_restrict ctx writes run a bs st s <=>
    ht_room_for ctx writes a bs /\ run a bs st s`;;

let ht_ev_restrict_cases_spec =
 `!allow pc stack ctx run save goal writes.
    ht_record_contract ht_drive_route allow T pc stack ctx run save goal ==>
    ht_record_contract ht_drive_route allow T pc stack ctx (ht_ev_restrict ctx writes run) save goal`;;

let HT_EV_RESTRICT_CASES = prove
 (ht_ev_restrict_cases_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_record_contract;ht_ev_restrict] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ok") (CONJUNCTS_THEN2 (LABEL_TAC "frame")
    (CONJUNCTS_THEN2 (LABEL_TAC "eof") (LABEL_TAC "step")))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hoare] THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    REMOVE_THEN "eof" (fun th -> MP_TAC(SPEC_ALL th)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (MATCH_MP_TAC o SPEC `s:x86state` o REWRITE_RULE[hoare]) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(fun h -> USE_THEN "step" (fun th ->
      LABEL_TAC "packet" (MATCH_MP th h)) THEN MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
    REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    USE_THEN "packet" HT_CALL_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC
      (MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN ASM_REWRITE_TAC[]]);;

let ht_ev_restrict_spec =
 `!pc stack ctx run save goal writes.
    ht_drive_contract T pc stack ctx run save goal ==>
    ht_drive_contract T pc stack ctx (ht_ev_restrict ctx writes run) save goal`;;

let HT_EV_RESTRICT = prove
 (ht_ev_restrict_spec,
  REWRITE_TAC[HT_DRIVE_RECORDS] THEN MATCH_ACCEPT_TAC (SPEC `T` HT_EV_RESTRICT_CASES));;

let HT_EV_SPANS = prove
 (`!ctx writes a bs c xs rest.
    ht_room_for ctx writes a bs /\ ht_take_record bs = SOME(c,xs,rest) ==>
    ht_room_for ctx writes (word_add a (word(2 + LENGTH xs))) rest /\
    ALL (nonoverlapping (word_add a (word 1),LENGTH xs)) writes /\
    ALL (nonoverlapping (word_add a (word(2 + LENGTH xs)),LENGTH rest)) writes`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC h THEN
      ASSUME_TAC(MATCH_MP HT_ROOM_FOR_TAIL h)) THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_room_for;ALL;HT_TAKE_RECORD;HT_TAKE_LINE]) THEN
  CONJ_TAC THEN (MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) && vfree_in `c:byte` (concl th))) THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC));;
let ht_ev_other = new_definition
 `ht_ev_other pc layout classes pool base cap cells ends room limit code writes <=>
    ht_link_clear pool layout writes /\
    ht_i_clear (FST layout) pc base cap cells ends room limit code writes /\
    ht_i_code_clear pc (FST layout) classes writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),32)) writes`;;

let ht_ev_rejoin_spec =
 `!pool pc stack layout classes areas base cap cells ends room limit code keep keep'
    a bs tys tms db ns pending s t writes c xs rest ns'.
    ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep
       a bs (tys,tms,db,ns,pending) s /\
    ht_ev_other pc layout classes pool base cap cells ends room limit code writes /\
    ht_protected writes s t /\ ht_take_record bs = SOME(c,xs,rest) /\ keep' t ==>
    ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep'
       (word_add a (word(2 + LENGTH xs))) rest (tys,tms,db,ns',pending) t`;;

let HT_EV_REJOIN = prove
 (ht_ev_rejoin_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_state;ht_ready;ht_queue_aux;ht_link_aux;FST;SND;
    ht_ev_other;ht_i_code_clear] THEN STRIP_TAC THEN
  let fix = vsubst [ht_t_ctx,`ctx:int64`] in
  let ws = `writes:(int64#num)list` and start = `s:x86state` in
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_CURSOR_RECORD (CONJ th h)))) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    ASSUME_TAC(MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_I_AUX_KEEP (CONJ th (CONJ h k)))))) THEN
  MP_TAC(SPECL [`pc:num`;ht_t_ctx;
      `tys:type list,tms:term list,db:(term list#term)list,ns:(num list)list,pending:ht_rule option`;
      `ps:(num#num)list`;start;`t:x86state`;ws] HT_QUEUE_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC THEN MAP_EVERY EXISTS_TAC [ws;start] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [ws;start;`t:x86state`;fix `word_add ctx (word 144):int64`;`8`]
      HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ARITH];
    MATCH_MP_TAC HT_I_DECLS_KEEP THEN MAP_EVERY EXISTS_TAC
      [mk_var("pool",type_of ht_projection_tm);ws;start] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ps:(num#num)list` THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC (fix `ht_stash ctx (tys,tms,db,ns,pending) ps t`) THEN REWRITE_TAC[ht_stash];
      RULE_ASSUM_TAC (REWRITE_RULE[ht_i_aux;ht_i_hold;ht_proof_aux]) THEN
      REWRITE_TAC[ht_i_aux;ht_i_hold;ht_proof_aux] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC [start;ws] THEN ASM_REWRITE_TAC[]]]);;
