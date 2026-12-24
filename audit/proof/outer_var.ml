(* The d path jumps to the qualified decoder with a user-variable
   prefix. The common decoder is also used after a c suffix check. *)
needs "../outer-proof/opaque_gate.ml";;
needs "../outer-proof/scheme.ml";;
needs "../../proof/outer_view.ml";;

let HT_OQ_LAYOUT =
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let rec fields tm =
    if fst(dest_type(type_of tm)) = "prod" then
      mk_icomb(`FST:A#B->A`,tm) :: fields(mk_icomb(`SND:A#B->B`,tm)) else [tm] in
  let earlier = [`prefix:byte`;`prior:num->type->bool`;`old:num->term->bool`] in
  GENL (earlier @ [layout]) (REWRITE_RULE[PAIR] (SPECL (earlier @ fields layout) HT_LAYOUT_Q));;

let HT_OQ_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_opaquegate_mc ht_wrapq_mc 1328;;
let HT_OD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_opaquegate_mc ht_scheme_mc 2197;;

let HT_OQ_VAR = prove
 (`!pc.
   ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+115))
     (\s. read RIP s = word(pc+1328) /\ read R14 s = word 118)
     (MAYCHANGE [RIP;R14] ,, MAYCHANGE [events])`,
  GEN_TAC THEN X86_SIM_TAC HT_OG_EXEC [1;2]);;

let HT_OQ_VAR_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;R14] ,, MAYCHANGE [events]) s t ==>
    read RBP t = read RBP s /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    ht_claim_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_oq_var_spec =
 `!pc stack ra layout classes a bs tys tms prior old.
    ht_wrapper_space layout ht_wrapq_mc (pc+1328) stack a bs classes ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+115) /\
          read RSP s = stack /\ read RBX s = FST layout /\
          read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
          ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
          ht_known prior old layout tys tms s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/
           ?tm. ht_read_qualified (word 118) tys tms (MAP val bs) = SOME tm /\
                ht_known prior old layout tys (CONS tm tms) s))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_writable layout stack) s t)`;;

let HT_OQ_VARIABLE = prove
 (ht_oq_var_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC(SPEC `pc:num` HT_OQ_VAR) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OQ_VAR_KEEP)) THEN
  MP_TAC(SPECL [`word 118:byte`;`prior:num->type->bool`;`old:num->term->bool`;
      mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
      `bs:byte list`;`a:int64`;`classes:int64`;`pc+1328`;`stack:int64`;`ra:int64`] HT_OQ_LAYOUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OQ_BYTES) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_digits;ht_shorts;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_digits;ht_shorts;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;VAL_WORD;DIMINDEX_8;ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[]:(int64#num)list`] THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN
    SPEC_TAC(mk_var("layout",type_of ht_layout_tm),mk_var("layout",type_of ht_layout_tm)) THEN
    REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear;GSYM ALLPAIRS_MEM;MEM];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_wrapper_frame;ht_protected;READ_COMPONENT_COMPOSE])) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`a':int64`;`n:num`]) THEN ASM_REWRITE_TAC[]);;
