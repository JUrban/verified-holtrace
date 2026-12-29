(* Internal nodes extend the same canonical graph as wire types.
   In particular no internal stamp becomes addressable as a type slot. *)
needs "../outer-proof/layout.ml";;

let ht_tybuild_mc = define_assert_from_elf "ht_tybuild_mc" "../tybuild.o"
 ([0x48;0x8b;0x7b;0x20;0x48;0x8b;0x73;0x28;0x48;0x8b;0x53;0x30;
   0x4c;0x8b;0x43;0x38;0xe8;0x0c;0x00;0x00;0x00;0x48;0x39;0xc6;
   0x48;0x0f;0x42;0xf0;0x48;0x89;0x73;0x28;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc))));;

let HT_TYBUILD_EXEC = X86_MK_EXEC_RULE ht_tybuild_mc;;

let ht_tybuild_out = new_definition
 `ht_tybuild_out names types ty ctx base cap tbl slots limit ws s <=>
    read RAX s = word 0 \/
    ?ns ks. ht_type_fields ctx base cap tbl slots limit (LENGTH ks) (LENGTH ws) s /\
            ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s /\
            ht_graph (ht_tykey names) ns ks /\ ns (val(read RAX s)) ty /\
            (!i u. types i u ==> ns i u) /\ ht_arena slots ws s`;;

let ht_tybuild_spec =
 `!names types ty k ctx base cap tbl slots limit ks ws pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ ht_tykey names types k ty /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    PAIRWISE nonoverlapping [(ctx,152);(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)] /\
    nonoverlapping (word pc,LENGTH ht_tybuild_mc) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_tybuild_mc);(word_sub stack (word 8),16)]
                      [(ctx,152);(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tybuild_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RCX s = k /\
           ht_type_fields ctx base cap tbl slots limit (LENGTH ks) (LENGTH ws) s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_tybuild_out names types ty ctx base cap tbl slots limit ws s)
      (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_add ctx (word 40));
                  memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`;;

let HT_TYBUILD = prove
 (ht_tybuild_spec,
  REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;fst HT_TYBUILD_EXEC;SOME_FLAGS;
              ht_type_fields;ht_arena;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`k:int64`] HT_HASH_BOUND) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYBUILD_EXEC (1--5) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_tybuild_mc,HT_TYBUILD_EXEC,33,ht_bind_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_BIND_SUBROUTINE)
   [`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;`tbl:int64`;`pc + 33`;
    `word_sub stack (word 8):int64`;`word(pc+21):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `ht_intern (ht_hash cap) cap ks k = NONE` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE [ASSUME `ht_intern (ht_hash cap) cap ks k = NONE`;
       ht_intern_result;HT_STORAGE;ht_heads]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    X86_STEPS_TAC HT_TYBUILD_EXEC (7--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_tybuild_out];ALL_TAC] THEN
  SUBGOAL_THEN `?ks' j. ht_intern (ht_hash cap) cap ks k = SOME(ks',j)`
      (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern (ht_hash cap) cap ks k = NONE)` THEN
    SPEC_TAC (`ht_intern (ht_hash cap) cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ht_tykey names`;`types:num->type->bool`;`ks:int64 list`;`ht_hash cap:int64->num`;
    `cap:num`;`k:int64`;`ty:type`;`ks':int64 list`;`j:num`] HT_GRAPH_INTERN) THEN
  ASM_SIMP_TAC[HT_TY_CODEC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ks:int64 list`;`cap:num`;`k:int64`;`ks':int64 list`;`j:num`]
               HT_NAME_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28)
                (ht_intern (ht_hash cap) cap ks k) s6` THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j /\ ~(j=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYBUILD_EXEC (7--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_tybuild_out] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`nodes':num->type->bool`;`ks':int64 list`] THEN
  ASM_REWRITE_TAC[ht_dictionary;ht_type_fields;HT_STORAGE;ht_heads;ht_arena] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `MAX (LENGTH (ks:int64 list)) j = LENGTH (ks':int64 list)` THEN
    SPEC_TAC (`LENGTH (ks':int64 list)`,`m:num`) THEN
    POP_ASSUM_LIST (K ALL_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    FIRST_ASSUM (fun h -> ACCEPT_TAC (CONJUNCT1(CONJUNCT2(REWRITE_RULE[ht_graph] h))))]);;

let ht_ty_writes = new_definition
 `ht_ty_writes (ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,
                  tb:int64,tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num) stack =
    [(word_sub stack (word 8):int64,8);(word_add ctx (word 40),8);
     (tybase,16*tc);(th,8*(2 EXP 28))]`;;

let ht_ty_frame = new_definition
 `ht_ty_frame layout stack s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read R11 t = read R11 s /\ read RCX t = read RCX s /\
    ht_protected (ht_ty_writes layout stack) s t`;;

let HT_TYBUILD_FRAME =
  let frame = vsubst ht_layout_types (rand(snd(dest_imp(concl(SPEC_ALL HT_TYBUILD))))) in
  let statement = vsubst [frame,`frame:x86state->x86state->bool`;
      ht_layout_tm,mk_var("layout",type_of ht_layout_tm)]
     `!s t. frame s t ==> ht_ty_frame layout stack s t` in
  GEN_ALL(prove(statement,
    REWRITE_TAC[ht_ty_frame;ht_ty_writes] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    ASSUME_TAC(SPECL [`tc:num`;`k:int64`] HT_HASH_BOUND) THEN
    REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC)));;

let ht_ty_site = new_definition
 `ht_ty_site layout pc n stack <=>
    ht_space layout /\
    nonoverlapping (word pc,n) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping [(word pc,n);(word_sub stack (word 8),16)] (ht_regions layout)`;;

let ht_tybuild_known_spec =
 `!prior old layout us vs k ty pc stack ra.
    ht_ty_site layout pc 110 stack /\ ht_tykey (\i x. F) prior k ty
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tybuild_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = FST layout /\ read RCX s = k /\
           ht_known prior old layout us vs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout us vs s))
      (ht_ty_frame layout stack)`;;

let HT_TYBUILD_KNOWN = prove
 (ht_tybuild_known_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ensures;FST] THEN
  MAP_EVERY X_GEN_TAC ([`prior:num->type->bool`;`old:num->term->bool`] @
    striplist dest_pair ht_layout_tm) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_known;ht_types_store;ht_dictionary] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NAMES_STORE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_ty_site;ht_space;ht_regions;ALLPAIRS;ALL;PAIRWISE]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;`ty:type`;`k:int64`;
    `ctx:int64`;`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;`tymax:num`;
    `ks:int64 list`;`tys:int64 list`;`pc:num`;`stack:int64`;`ra:int64`] HT_TYBUILD) THEN
  REWRITE_TAC[PAIRWISE;ALL;ALLPAIRS;fst HT_TYBUILD_EXEC] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TYKEY_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`\i:num x:string. F`;`prior:num->type->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status")))
     (ASSUME_TAC o SPEC_ALL o MATCH_MP HT_TYBUILD_FRAME)) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "status" (MP_TAC o REWRITE_RULE[ht_tybuild_out]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_ty_frame))) THEN
  DISJ2_TAC THEN REWRITE_TAC[ht_known] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ns:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_NAMES;
    REWRITE_TAC[ht_types_store] THEN MAP_EVERY EXISTS_TAC [`ks':int64 list`;`tys:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TY_ENTRIES_EXTEND THEN
    EXISTS_TAC `types:num->type->bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC HT_TERMS_STORE_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_KEEP_TERMS;FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph])];
    REWRITE_TAC[ht_add_graph] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ht_ty_writes (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) stack`;
                        `s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_term_regions;ht_ty_writes;ALLPAIRS;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;
