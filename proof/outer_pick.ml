(* The c preflight leaves all old declarations and the symbol table
   unchanged, including on the built-in equality and choice path. *)
needs "../../proof/outer_pending.ml";;

let ht_outer_c_writes = new_definition
 `ht_outer_c_writes layout callsp =
    CONS (ht_visit_area callsp,49152) (ht_writable layout (word_sub callsp (word 8)))`;;

let ht_outer_c_space = new_definition
 `ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    ht_outer_scratch a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc [(word_sub callsp (word 24),24)] /\
    nonoverlapping (word_sub callsp (word 24),24) (classes,512) /\
    ht_outer_qplace a bs pc layout (word_sub callsp (word 8)) classes /\
    ht_oq_space (pc+15185) callsp layout symbols nc /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc (ht_outer_c_writes layout callsp)`;;

let ht_outer_pick = new_definition
 `ht_outer_pick pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc u input xs more env rest fresh tys tms db ns pending s <=>
    ht_outer_return_to u xs more pc stack (FST layout) s /\ ht_input s (word_add u (word 1)) xs /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms (SOME 99) u input (tys,tms,db,ns,pending) s /\
    ht_oq_selected (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) (word_add u (word 1)) (word(LENGTH xs)) s`;;

let ht_outer_pick_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\ val c = 99 ==>
    ensures x86
     (ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending)
     (ht_outer_pick pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc u input xs more env rest fresh tys tms db ns pending)
     (\s t. ht_claim_regs s t /\ ht_protected [(word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 24),24)] s t)`;;

let HT_OUTER_PICK = prove
 (ht_outer_pick_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_outer_c_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_outer_arrived] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 99`;ht_outer_flag;ARITH;
      HT_OUTER_SPLIT;ht_outer_extra;ht_outer_fixed]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 99`;ht_outer_select;ARITH;
      ht_outer_landing] (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (fun h ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_STASH h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_VIEW;ht_outer_base;ht_static] h)) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
    STRIP_ASSUME_TAC (MATCH_MP HT_I_TYPE_COUNT (CONJ p d)))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  MP_TAC(SPECL [`pc+15185`;sp;ht_t_ctx;`word_add u (word 1):int64`;`xs:byte list`;`classes:int64`;
    `LENGTH(tys:type list)`] HT_OQ_ENTER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_scratch;ht_outer_exit_clear;ALL] o
       check (fun h -> fst(strip_comb(concl h)) = `ht_outer_scratch`)) THEN
    ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
    MP_TAC(SPECL ([`a:int64`;`bs:byte list`] @ ht_outer_row @ [`[(word_sub (word_sub (word_sub (stack:int64) (word 24)) (word 8)) (word 24),24)]`]) HT_OUTER_PAYLOAD) THEN
    ASM_REWRITE_TAC[ALL] THEN DISCH_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_og_now THEN
  MP_TAC(SPECL (ht_outer_params @ ht_outer_row @ [`env:(string#term)list`;`rest:(string#term option)list`;
     `fresh:bool`] @ striplist dest_pair ht_outer_st @ [`[(word_sub (word_sub (word_sub (stack:int64) (word 24)) (word 8)) (word 24),24)]`;`s:x86state`;`t:x86state`])
      HT_OUTER_RETAIN) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (fun h -> MP_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 99`;ht_outer_flag;ARITH]
     (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_outer_pick]]);;

let HT_OUTER_C_JOIN = prove
 (`!layout stack s t u.
    ht_protected [(word_sub stack (word 24),24)] s t /\
    ht_protected (CONS (ht_visit_area stack,49152) (ht_writable layout (word_sub stack (word 8)))) t u
    ==> ht_protected (ht_outer_c_writes layout stack) s u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_c_writes;ht_protected;ALL;ht_visit_area] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN TRANS_TAC EQ_TRANS `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC]);;

let HT_OUTER_C_OFFSET = prove
 (`!pc. word_sub (word(pc+15185)) (word 582):int64 = word(pc+14603)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_outer_primitive_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\ val c = 99 /\
    ht_fp_progress whole env rest /\ ALL ht_wt tms /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_outer_return_to u xs more pc stack (FST layout) s /\ ht_input s (word_add u (word 1)) xs /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms (SOME 99) u input (tys,tms,db,ns,pending) s /\
    read RDI s = word_add u (word 1) /\ read RSI s = word(LENGTH xs) /\
    read RSP s = word_sub (word_sub stack (word 24)) (word 8) /\ read RIP s = word_sub (word(pc+15185)) (word 582) /\
    read RCX s = FST layout /\ read RDX s = word 99 ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_PRIMITIVE = prove
 (ht_outer_primitive_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_return_to;HT_OUTER_C_OFFSET] THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL (ht_outer_call_args @ [`s:x86state`]) HT_OUTER_ORDINARY) THEN
  ASM_REWRITE_TAC[ht_outer_flag;ht_export_route;ht_export_call;FST;SND;ARITH]);;
