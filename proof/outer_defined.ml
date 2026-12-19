(* In the defined branch preserve the original lower bound on term
   IDs across the decoder, then use the resolved node to advance the
   original driver state. *)
needs "../../proof/outer_pick.ml";;

let ht_outer_defined_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s r.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 99 /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s /\
    ht_claim_regs s r /\ ht_protected [(word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 24),24)] s r /\
    ht_outer_return_to u xs more pc stack (FST layout) r /\ ht_input r (word_add u (word 1)) xs /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms (SOME 99) u input (tys,tms,db,ns,pending) r /\
    read RDI r = word_add u (word 1) /\ read RSI r = word(LENGTH xs) /\
    read RIP r = word((pc+15185)+1328) /\
    read RSP r = word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8) /\
    read R14 r = word 99 /\
    read (memory :> bytes64 (word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8))) r = word((pc+15185)+209) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) r`;;

let HT_OUTER_DEFINED = prove
 (ht_outer_defined_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_c_space;ht_outer_return_to;ht_claim_regs;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;ht_ledger;ht_outer_landing;
    HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_linked]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_outer_base;
     ht_static;ht_outer_extra;ht_outer_fixed]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_scratch;ht_outer_isolated;ht_link_clear;
    LET_DEF;LET_END_DEF] o check (fun h -> fst(strip_comb(concl h)) = `ht_outer_scratch`)) THEN
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let args = [`pc+15185`;sp;`word(pc+54):int64`;layout;`symbols:int64`;`nc:num`;
      `pc:num`;`word_sub stack (word 24):int64`;`classes:int64`;`env:(string#term)list`;
      `tys:type list`;`tms:term list`;`prior:num->type->bool`;`old:num->term->bool`;
      `word_add u (word 1):int64`;`xs:byte list`;
      `\tm. ht_opaque_term env tys tms (CONS 99 (MAP val (xs:byte list))) = SOME tm`] in
  MP_TAC(SPECL args HT_OQ_INSERT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HT_OQ_HISTORY] THEN MATCH_MP_TAC HT_OQ_SPACE THEN MAP_EVERY EXISTS_TAC
      [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_oq_fixed] THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub (word_sub (word_sub (stack:int64) (word 24)) (word 8)) (word 24),24)]`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`;ht_claim_regs] THEN
  let writes = mk_icomb(mk_icomb(`ht_outer_c_writes`,layout),sp) in
  let call = SPECL (ht_outer_call_args @ [writes;`prior:num->type->bool`;`old:num->term->bool`;
      `tm:term`;`s:x86state`;`t:x86state`]) HT_OUTER_ADDED in
  STRIP_TAC THEN MATCH_MP_TAC call THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  MATCH_MP_TAC HT_OUTER_C_JOIN THEN EXISTS_TAC `r:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_outer_c_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 99 /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_C = prove
 (ht_outer_c_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;ht_ledger]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  MP_TAC(SPECL ht_outer_call_args HT_OUTER_PICK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN REWRITE_TAC[ht_outer_pick;ht_oq_selected] THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_OUTER_ABORT THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (fun h -> MATCH_ACCEPT_TAC (CONJUNCT1(CONJUNCT2
      (MATCH_MP HT_OUTER_STASH (CONJUNCT1(REWRITE_RULE[HT_OUTER_SPLIT] h))))));
    MATCH_MP_TAC(SPECL (ht_outer_call_args @ [`r:x86state`]) HT_OUTER_PRIMITIVE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL (ht_outer_call_args @ [`s:x86state`;`r:x86state`]) HT_OUTER_DEFINED) THEN
    ASM_REWRITE_TAC[]]);;
