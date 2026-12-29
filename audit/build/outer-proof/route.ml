(* Route every declared opcode with the same state and frame guarantees. *)
needs "../outer-proof/layout.ml";;

let HT_SHIFT_AREAS = prove
 (`!areas:(int64#num)list. !pc offset n m.
    ALL (nonoverlapping (word pc,n)) areas /\ offset + m <= n
    ==> ALL (nonoverlapping (word(pc+offset),m)) areas`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_WRAPPER_SUB = prove
 (`!layout code sub pc offset stack a bs classes.
    ht_wrapper_space layout code pc stack a bs classes /\ offset + LENGTH sub <= LENGTH code
    ==> ht_wrapper_space layout sub (pc+offset) stack a bs classes`,
  REWRITE_TAC[ht_wrapper_space;ALL;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC;ASM_MESON_TAC[HT_SHIFT_AREAS]]);;

let ht_at_branch = new_definition
 `ht_at_branch s t <=>
    read RSP t = read RSP s /\ read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read RDX t = read RDX s /\ read RCX t = read RCX s /\ read memory t = read memory s`;;

let HT_AT_BRANCH = prove
 (`!s t. (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
          ==> ht_at_branch s t`,
  REWRITE_TAC[ht_at_branch] THEN HT_READ_FRAME_TAC);;

let HT_BRANCH_DECLS = prove
 (`!prior old layout us vs s t. ht_at_branch s t /\ ht_known prior old layout us vs s ==> ht_known prior old layout us vs t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_at_branch;ht_known;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;ht_storage;ht_heads;ht_arena;
      ht_chain;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let HT_BRANCH_FRAME = prove
 (`!s t u layout stack. ht_at_branch s t /\ ht_wrapper_frame layout stack t u
      ==> ht_wrapper_frame layout stack s u`,
  REWRITE_TAC[ht_at_branch;ht_wrapper_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let ht_declaration_opcode = new_definition
 `ht_declaration_opcode k <=>
    k = 101 \/ k = 102 \/ k = 100 \/ k = 99 \/ k = 98 \/ k = 97`;;

let ht_route_spec =
 `!prior old k ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs
    bs a classes pc stack ra.
    ht_declaration_opcode k /\
    ht_wrapper_space (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
                     ht_dispatch_mc pc stack a bs classes
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_dispatch_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = word k /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
           ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
           ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
             ?us' vs'. ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us' vs' s /\
                (!db ns pending.
                  ht_advance (CONS k (MAP val bs)) (us,vs,db,ns,pending) =
                    SOME(us',vs',db,ns,pending))))
      (ht_wrapper_frame (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) stack)`;;

let ht_route_tac (offset,wrap,exec,entry) =
  let pc' = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral offset) in
  MP_TAC(INST [pc',`pc:num`] (SPEC_ALL wrap)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_WRAPPER_SUB THEN EXISTS_TAC `ht_dispatch_mc` THEN
    ASM_REWRITE_TAC[fst HT_DISPATCH_EXEC;fst exec] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `t:x86state`) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP entry) THEN
  ASM_REWRITE_TAC[ht_dispatch_offset] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC HT_BRANCH_FRAME THEN
                   EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]];;

let HT_ROUTE_KNOWN = prove
 (ht_route_spec,
  let entry n = el n (CONJUNCTS HT_DISPATCH_TARGETS) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "decl") (LABEL_TAC "space")) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word k:int64`;`pc:num`] HT_DISPATCH) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_AT_BRANCH)) THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_at_branch] o check (fun th -> concl th = `ht_at_branch s t`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs t`
     ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BRANCH_DECLS THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_dispatch_mc` ASSUME_TAC THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_dispatch_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  REMOVE_THEN "decl" MP_TAC THEN REWRITE_TAC[ht_declaration_opcode] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> SUBST_ALL_TAC th) THENL
   [ht_route_tac (61,HT_LAYOUT_E,HT_WRAPE_EXEC,entry 0);
    ht_route_tac (931,HT_LAYOUT_F,HT_WRAPF_EXEC,entry 1);
    ht_route_tac (1766,HT_LAYOUT_D,HT_WRAPD_EXEC,entry 2);
    ht_route_tac (2604,HT_LAYOUT_C,HT_WRAPC_EXEC,entry 3);
    ht_route_tac (3421,HT_LAYOUT_B,HT_WRAPB_EXEC,entry 4);
    ht_route_tac (4253,HT_LAYOUT_A,HT_WRAPA_EXEC,entry 5)]);;

let HT_ROUTE =
  REWRITE_RULE[HT_KNOWN_EMPTY]
    (SPECL [`\i:num x:type. F`;`\i:num x:term. F`] HT_ROUTE_KNOWN);;
