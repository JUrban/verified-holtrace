(* Bridge successful ordinary handler returns to the extended reader.
   Only abstraction and term substitution require the extra guards. *)
needs "../../proof/outer_post.ml";;

let ht_outer_new = vsubst
    (map (fun v -> mk_var(fst(dest_var v)^"'",type_of v),v) (striplist dest_pair ht_outer_st)) ht_outer_st;;

let ht_outer_continue_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u xs k args env rest fresh tys tms db ns pending tys' tms' db' ns' pending' z s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    k < 256 /\ ~(k = 100) /\ ~(k = 67) /\ ~(k = 88) /\ (k = 116 ==> ~fresh) /\
    ht_fp_progress whole env rest /\
    ht_set_advance (CONS k args) (tys,tms,db,ns,pending) = SOME (tys',tms',db',ns',pending') /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) z s /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest (ht_outer_flag k fresh) tms (SOME k)
       u xs (tys',tms',db',ns',pending') s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs (CONS k args) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_CONTINUE = prove
 (ht_outer_continue_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_OUTER_SPLIT] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d -> ASSUME_TAC(MATCH_MP HT_OUTER_READY (CONJ p d)))) THEN
  MATCH_MP_TAC HT_OUTER_ACCEPT THEN
  MAP_EVERY EXISTS_TAC ([`env:(string#term)list`;`rest:(string#term option)list`;
     `ht_overlay_flag (CONS k args) fresh`] @ striplist dest_pair ht_outer_new @ [`k:num`;`z:int64`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_UPDATE THEN MAP_EVERY EXISTS_TAC
      (striplist dest_pair ht_outer_st @ [`tys':type list`;`db':(term list#term)list`;
       `ns':(num list)list`;`pending':ht_rule option`]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OG_NEED THEN MAP_EVERY EXISTS_TAC
     [ht_outer_st;`args:num list`;`ps:(num#num)list`;`base:int64`;`cap:num`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`env:(string#term)list`;`fresh:bool`;`k:num`;`args:num list`;ht_outer_st;ht_outer_new]
      HT_IMPORT_STEP) THEN ASM_REWRITE_TAC[ht_attach;ht_ax_step;HD;NOT_CONS_NIL]]);;

let ht_outer_ordinary_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ~(val c = 100) /\ ~(val c = 67) /\ ~(val c = 88) /\ (val c = 116 ==> ~fresh) /\
    ht_fp_progress whole env rest /\ ALL ht_wt tms /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_export_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest
       (ht_outer_flag (val c) fresh) tms (SOME(val c)) u input (tys,tms,db,ns,pending) s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_ORDINARY = prove
 (ht_outer_ordinary_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "common") STRIP_ASSUME_TAC) THEN
  USE_THEN "common" (fun h ->
    let contract = MATCH_MP (INST [`ht_outer_flag (val(c:byte)) fresh`,`fresh:bool`]
      (ht_outer_handler `SOME(val(c:byte))`)) h in
    let body = funpow 3 CONJUNCT2 (REWRITE_RULE[ht_export_contract] contract) in
    MP_TAC(SPECL [ht_outer_st;`input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] body)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_policy_live;ht_term_live];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_policy_advance;EXISTS_PAIR_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "keep") (DISJ_CASES_THEN2 ASSUME_TAC
       (itlist X_CHOOSE_THEN (striplist dest_pair ht_outer_new) STRIP_ASSUME_TAC)))) THENL
   [MATCH_MP_TAC HT_OUTER_REJECT THEN
    REMOVE_THEN "keep" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_keep;ht_ev_extra;ht_outer_extra;ht_outer_fixed]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `read RAX t = word 0`]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OUTER_CONTINUE THEN
    MAP_EVERY EXISTS_TAC ([`a:int64`;`bs:byte list`;`goal:term`;`rest:(string#term option)list`] @
       striplist dest_pair ht_outer_new @ [`read RAX t:int64`]) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH]]);;
