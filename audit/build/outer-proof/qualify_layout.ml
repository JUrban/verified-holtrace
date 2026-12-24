(* The same known-ID and footprint invariants apply to the qualified
   payload. A subsequent constant lookup can reject a type mismatch. *)
needs "../outer-proof/layout.ml";;
needs "../outer-proof/wrapq.ml";;
needs "../../proof/opaque_stream.ml";;

let ht_layout_q_spec =
 `!prefix prior old ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs
    bs a classes pc stack ra.
    ht_wrapper_space (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
                     ht_wrapq_mc pc stack a bs classes
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_wrapq_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read R14 s = word(val(prefix:byte)) /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
           ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
           ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
             ?tm. ht_read_qualified prefix us vs (MAP val bs) = SOME tm /\
               ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
                 us (CONS tm vs) s))
      (ht_wrapper_frame (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) stack)`;;

let HT_LAYOUT_Q = prove
 (ht_layout_q_spec,
  ht_layout_call_tac HT_WRAPQ
   ([`prefix:byte`] @ ht_layout_term_args @ [`ns:int64 list`] @ ht_layout_sources @
    [`nb:int64`;`nc:num`;`nh:int64`] @ ht_layout_target) HT_WRAPD_FRAME THEN
  DISJ2_TAC THEN EXISTS_TAC `tm:term` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_KNOWN_TERM THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`names':num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ht_layout_keep_tac HT_WRAPD_PROTECTED);;

let HT_READ_QUALIFIED = prove
 (`!prefix us vs args tm. ht_read_qualified prefix us vs args = SOME tm <=>
    ?i rest name. ht_read_index (LENGTH us) args = SOME(i,rest) /\ ht_symbol rest = SOME name /\
     tm = Var (CONS (ht_char(val prefix)) name) (EL i us)`,
  REWRITE_TAC[ht_read_qualified;ht_read_tmline;HT_TYPED_VARIABLE;HT_BIND_ASSOC;
    ht_var;ht_bind;HT_BIND;EXISTS_PAIR_THM;option_INJ;RIGHT_EXISTS_AND_THM] THEN MESON_TAC[]);;

let HT_QUALIFY_TAGS = prove
 (`ht_char(val(word 118:byte)) = HD "v" /\ ht_char(val(word 99:byte)) = HD "c"`,
  REWRITE_TAC[ht_char;VAL_WORD;DIMINDEX_8;HD] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_READ_USER = prove
 (`!env tys tms args tm.
   ht_read_qualified (word 118) tys tms args = SOME tm ==>
    ht_opaque_term env tys tms (CONS 100 args) = SOME tm`,
  REWRITE_TAC[HT_READ_QUALIFIED;HT_QUALIFY_TAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_opaque_term;ht_opaque_node;ht_bind;ht_user;ht_wt;typeof;ht_binder_ok]);;

let HT_HISTORY_FRESH = prove
 (`!env name rhs. ht_history env /\ ht_origin env name = SOME rhs ==>
    ~(name = "=") /\ ~(name = "@")`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ht_history;ht_origin;option_DISTINCT;ht_intro;ht_fresh] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_READ_DEFINED = prove
 (`!env tys tms args tm name ty.
   ht_history env /\ ht_read_qualified (word 99) tys tms args = SOME tm /\
   tm = Var (ht_const name) ty /\ ht_specializes env name ty ==>
   ht_opaque_term env tys tms (CONS 99 args) = SOME tm`,
  REWRITE_TAC[HT_READ_QUALIFIED;HT_QUALIFY_TAGS;ht_const] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `rest:num list`
     (X_CHOOSE_THEN `n:string` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `n:string = name /\ EL i tys = (ty:type)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[term_INJ;CONS_11];ALL_TAC] THEN
  SUBGOAL_THEN `~(rest = [61]) /\ ~(rest = [64])` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(name = "=") /\ ~(name = "@")` MP_TAC THENL
     [ASM_MESON_TAC[HT_HISTORY_FRESH;HT_SPECIALIZES];ALL_TAC] THEN
    SUBGOAL_THEN `ht_text "=" = [61] /\ ht_text "@" = [64]` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    ASM_MESON_TAC[HT_SYMBOL;HT_TEXT];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_opaque_term;ht_opaque_node;ht_typed_node;ht_candidate;ht_read_const;
    ht_try;ht_bind;ht_const;ht_wt;typeof;ht_binder_ok;ARITH_EQ]);;
