(* The d record contributes exactly one user variable to the graph.
   On success all old index entries and theorem slots remain valid. *)
needs "../../proof/outer_slot.ml";;

let ht_outer_call_args =
  ht_outer_args @ ht_outer_row @ [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
  striplist dest_pair ht_outer_st;;

let ht_outer_d_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_qplace a bs pc layout (word_sub (word_sub stack (word 24)) (word 8)) classes /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_outer_suffix a bs u input /\ val c = 100 /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_D = prove
 (ht_outer_d_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;ht_outer_landing;
    HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_linked;ht_outer_base;ht_static;ht_outer_extra;ht_outer_fixed]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL [`pc+15185`;sp;`word(pc+54):int64`;layout;`classes:int64`;
    `word_add u (word 1):int64`;`xs:byte list`;`tys:type list`;`tms:term list`;
    `prior:num->type->bool`;`old:num->term->bool`] HT_OQ_VARIABLE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_OQ_SPACE THEN MAP_EVERY EXISTS_TAC
      [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(c:byte) = 100`;ht_outer_select;ARITH]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`] THEN
  let writes = mk_icomb(mk_icomb(`ht_writable`,layout),sp) in
  let call tm = SPECL (ht_outer_call_args @ [writes;`prior:num->type->bool`;`old:num->term->bool`;
      tm;`s:x86state`;`t:x86state`]) HT_OUTER_ADDED in
  STRIP_TAC THENL
   [MATCH_MP_TAC(call `tm:term`) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(call `tm:term`) THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MATCH_MP_TAC HT_READ_USER THEN ASM_REWRITE_TAC[]]);;
