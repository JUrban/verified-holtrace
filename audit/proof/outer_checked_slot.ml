(* The nested qualified decoder may allocate a slot before checking
   its instance. Only the successful check makes that slot usable. *)
needs "../../proof/outer_resolve.ml";;

let ht_oq_space = new_definition
 `ht_oq_space pc stack layout symbols nc <=>
    let writes = ht_writable layout (word_sub stack (word 8)) in
    ht_outer_lookup_space pc stack layout symbols nc /\
    ALL (nonoverlapping (word pc,3578)) writes /\
    ALL (nonoverlapping (stack,8)) writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 368),8)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ht_known_clear layout [(ht_visit_area stack,3145728)]`;;

let ht_oq_fixed = new_definition
 `ht_oq_fixed pc stack ra layout symbols nc env tms s <=>
    bytes_loaded s (word pc) ht_opaquegate_mc /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add (FST layout) (word 368))) s = symbols /\
    ht_od_table symbols nc env tms s`;;

let ht_oq_fixed_spec =
 `!pc stack ra layout symbols nc env tms s t.
    ht_oq_space pc stack layout symbols nc /\
    ht_oq_fixed pc stack ra layout symbols nc env tms s /\
    ht_protected (ht_writable layout (word_sub stack (word 8))) s t ==>
    ht_oq_fixed pc stack ra layout symbols nc env tms t`;;

let HT_OQ_FIXED = prove
 (ht_oq_fixed_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_oq_space;ht_oq_fixed;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let w = mk_icomb(mk_icomb(`ht_writable`,mk_var("layout",type_of ht_layout_tm)),
     `word_sub stack (word 8):int64`) in
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded];
    ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[]] THEN
  W(fun (_,goal) ->
    let a = rand(rand(rand(rator(lhs goal)))) in
    MP_TAC(SPECL [a;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD)) THEN ASM_REWRITE_TAC[]);;

let ht_oq_checked_spec =
 `!pc stack ra layout symbols nc home body classes env tys tms prior old args z accept.
    ht_oq_space pc stack layout symbols nc /\ ht_place layout home body classes /\ ht_oq_permits env tys tms args accept ==>
    ensures x86
     (\s. ht_oq_fixed pc stack ra layout symbols nc env tms s /\
          read RBX s = FST layout /\ read RIP s = word(pc+209) /\ read RSP s = stack /\ read RAX s = z /\
          (z = word 0 \/ ?tm. ht_read_qualified (word 99) tys tms args = SOME tm /\
                              ht_known prior old layout tys (CONS tm tms) s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/
           ?tm. accept tm /\
                ht_known prior old layout tys (CONS tm tms) t))
     (ht_visit_post stack)`;;

let HT_OQ_CHECKED = prove
 (ht_oq_checked_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_oq_fixed;ht_oq_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_OR_EXISTS_THM] THEN
  DISCH_THEN (fun h ->
    let rev = rev(CONJUNCTS h) in MAP_EVERY ASSUME_TAC (tl rev) THEN
    X_CHOOSE_THEN `tm:term` (LABEL_TAC "status") (hd rev)) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;ht_t_ctx;`env:(string#term)list`;
     `tys:type list`;`tms:term list`;`args:num list`;`tm:term`;`z:int64`;`accept:term->bool`] HT_OQ_RESOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REMOVE_THEN "status" (STRIP_ASSUME_TAC o
      REWRITE_RULE[ASSUME `~(z:int64 = word 0)`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OQ_SITE THEN
    MAP_EVERY EXISTS_TAC [`symbols:int64`;`nc:num`;`tys:type list`;`home:num`;`body:int64`;`classes:int64`] THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_KNOWN_DECLS) THEN ASM_SIMP_TAC[HT_OD_GROW];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_od_accept] THEN STRIP_TAC THEN
  ht_og_now THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `tm:term` THEN
  REMOVE_THEN "status" (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(z:int64 = word 0)`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`[(ht_visit_area stack,3145728)]`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_post]) THEN ASM_REWRITE_TAC[]);;

let ht_oq_insert_spec =
 `!pc stack ra layout symbols nc home body classes env tys tms prior old a bs accept.
    ht_oq_space pc stack layout symbols nc /\ ht_place layout home body classes /\
    ht_oq_permits env tys tms (MAP val bs) accept /\
    ht_wrapper_space layout ht_wrapq_mc (pc+1328) (word_sub stack (word 8)) a bs classes ==>
    ensures x86
     (\s. ht_oq_fixed pc stack ra layout symbols nc env tms s /\
          read RBX s = FST layout /\ read RIP s = word(pc+1328) /\
          read RSP s = word_sub stack (word 8) /\ read R14 s = word 99 /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+209) /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
          ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\ ht_known prior old layout tys tms s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/
           ?tm. accept tm /\
                ht_known prior old layout tys (CONS tm tms) t))
     (\s t. ht_claim_regs s t /\ ht_protected (CONS (ht_visit_area stack,3145728) (ht_writable layout (word_sub stack (word 8)))) s t)`;;

let HT_OQ_INSERT = prove
 (ht_oq_insert_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL [`word 99:byte`;`prior:num->type->bool`;`old:num->term->bool`;
      layout;`tys:type list`;`tms:term list`;`bs:byte list`;`a:int64`;`classes:int64`;
      `pc+1328`;`word_sub stack (word 8):int64`;`word(pc+209):int64`] HT_OQ_LAYOUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_oq_fixed]) THEN
    ASM_SIMP_TAC[HT_OQ_BYTES;VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "status") (STRIP_ASSUME_TAC o REWRITE_RULE[ht_wrapper_frame])) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;layout;`symbols:int64`;`nc:num`;
      `home:num`;`body:int64`;`classes:int64`;`env:(string#term)list`;`tys:type list`;`tms:term list`;
      `prior:num->type->bool`;`old:num->term->bool`;`MAP val (bs:byte list)`;`read RAX u:int64`;`accept:term->bool`] HT_OQ_CHECKED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OQ_FIXED THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_post;ht_claim_regs])) THEN
  ht_og_now THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL]) THEN REWRITE_TAC[ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;
