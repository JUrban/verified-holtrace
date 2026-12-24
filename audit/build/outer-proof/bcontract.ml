(* The caller sees one write footprint for both constructor paths. *)
needs "../outer-proof/bfull.ml";;

let ht_b_writes = new_definition
 `ht_b_writes (ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,
                  tb:int64,tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num) stack arr n =
    [(word_sub stack (word 80):int64,80);(arr:int64,8*(2+n));
     (word_add ctx (word 40),8);(tybase,16*tc);(th,8*(2 EXP 28));
     (word_add ctx (word 104),8);(tb,8*tymax)]`;;

let ht_b_frame = new_definition
 `ht_b_frame layout stack arr n s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (ht_b_writes layout stack arr n) s t`;;

let HT_B_FRAME = prove
 (`!layout stack arr n s t. ht_bf_frame layout stack arr n s t ==> ht_b_frame layout stack arr n s t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_bf_frame;ht_b_frame;ht_protected;ht_b_writes;
    ht_bf_writes;ht_bf_area;ht_tex_writes;ht_tex_inner;ht_tex_stack;ht_tres_writes;
    ht_chn_writes;ht_ty_writes;ht_tc_writes;ALL_APPEND;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_b_layout = new_definition
 `ht_b_layout layout a bs tbl arr n pc stack rs <=>
    ht_space layout /\ LENGTH(bs:byte list) < 2 EXP 64 - 1 /\ 2+n <= 2 EXP 61 /\
    ALLPAIRS nonoverlapping
      [(word pc,1843);(word_sub stack (word 80),88);(arr,8*(2+n));(word_add (FST layout) (word 456),24)]
      (ht_regions layout) /\
    ALL (nonoverlapping (word_sub stack (word 80),80))
      [(word pc,1843);(FST layout,480);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (arr,8*(2+n)))
      [(word pc,1843);(FST layout,480);(a,LENGTH bs);(tbl,512);(word_sub stack (word 80),88)] /\
    ALLPAIRS nonoverlapping rs (ht_b_writes layout stack arr n)`;;

let HT_B_DIRECTORY_CLEAR = prove
 (`!layout stack arr n rs. ALLPAIRS nonoverlapping rs (ht_b_writes layout stack arr n) ==>
    ALLPAIRS nonoverlapping rs [ht_bf_area stack] /\
    ALLPAIRS nonoverlapping rs [(ht_tex_stack stack,8)] /\
    ALLPAIRS nonoverlapping rs
      (ht_tres_writes (ht_tex_stack stack) arr n)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_b_writes;ht_bf_area;ht_tex_stack;ht_tres_writes] THEN
  REPEAT GEN_TAC THEN SPEC_TAC (`rs:(int64#num)list`,`rs:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_B_LAYOUT = prove
 (`!ctx nb nc nh tybase tc th tb tymax base cap heads mb slots a bs tbl arr n pc stack rs ws.
    ht_b_layout (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
                a bs tbl arr n pc stack rs /\ LENGTH ws <= tymax ==>
    ht_bf_site (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
               a bs tbl ctx tb ws arr n pc stack rs`,
  REWRITE_TAC[ht_b_layout] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_B_DIRECTORY_CLEAR) THEN
  REWRITE_TAC[ht_bf_site;ht_tex_site;ht_tres_regions;APPEND;ALLPAIRS] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ht_bf_room;ht_bf_area;ht_tex_clear;ht_tres_room;ht_tres_site;ht_chn_site;
    ht_chn_room;ht_tex_inner;ht_tex_stack;ht_tres_writes;ht_chn_writes;ht_ty_writes;
    ht_ty_site;ht_tc_site;ht_known_clear;ht_name_regions;ht_type_regions;ht_term_regions;
    ht_regions;ALLPAIRS;ALL_APPEND;ALL;FST] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_space;ht_regions;ALLPAIRS;PAIRWISE;ALL;FST]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  REWRITE_TAC[ht_space;ht_regions;PAIRWISE;ALL] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC]);;

let HT_B_CATALOG_MONO = prove
 (`!ds rs prior types p s.
    ht_catalog rs prior p ds s /\ (!j ty. prior j ty ==> types j ty)
    ==> ht_catalog rs types p ds s`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_catalog;ht_op_row] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:int64`;`bs:byte list`;`j:num`] THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `prior:num->type->bool` THEN ASM_REWRITE_TAC[]]);;

let ht_b_directory = new_definition
 `ht_b_directory ctx ds prior rs p i s <=>
    read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word i /\
    prior i Ind /\ ht_catalog rs prior p (ht_operators ds) s`;;

let HT_B_DIRECTORY_FOOTPRINT = prove
 (`!ctx ds prior rs p i.
    ht_footprint (CONS (word_add ctx (word 456),24) rs)
      (ht_b_directory ctx ds prior rs p i)`,
  REWRITE_TAC[ht_footprint;ht_b_directory] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ALL;ht_same_words] o MATCH_MP HT_AGREE_RANGES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY (MP_TAC o C SPEC h) [`0`;`8`;`16`]) (K ALL_TAC)) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ht_operators ds`;`rs:(int64#num)list`;`prior:num->type->bool`;`p:int64`]
       HT_CATALOG_FOOTPRINT) THEN REWRITE_TAC[ht_footprint] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_agrees;MEM]) THEN REWRITE_TAC[ht_agrees] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let HT_B_DIRECTORY_CLEAR_ALL = prove
 (`!layout a bs tbl arr n pc stack rs.
    ht_b_layout layout a bs tbl arr n pc stack rs ==>
    ALLPAIRS nonoverlapping (CONS (word_add (FST layout) (word 456),24) rs)
      (ht_b_writes layout stack arr n)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_b_layout;ht_regions;ALLPAIRS;ALL;ht_b_writes;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  NONOVERLAPPING_TAC);;

let ht_b_ready = new_definition
 `ht_b_ready layout prior old us vs ds a bs tbl arr n pc stack ra rs p i s <=>
    bytes_loaded s (word pc) ht_bfull_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = FST layout /\ read R12 s = arr /\ read R15 s = word n /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
    ht_known prior old layout us vs s /\ ht_b_directory (FST layout) ds prior rs p i s`;;

let HT_B_PREPARE = prove
 (`!layout prior old us vs ds a bs tbl arr n pc stack ra rs p i s.
    ht_b_layout layout a bs tbl arr n pc stack rs /\
    ht_b_ready layout prior old us vs ds a bs tbl arr n pc stack ra rs p i s ==>
    ?types tb ws.
      (!j ty. prior j ty ==> types j ty) /\
      ht_bf_site layout a bs tbl (FST layout) tb ws arr n pc stack rs /\
      ht_entries (ht_type_slot types) us ws /\ types i Ind /\
      ht_bf_entry a bs tbl (FST layout) tb ws arr n pc stack ra p ds i s /\
      ht_catalog rs types p (ht_operators ds) s /\ ht_known types old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_b_ready;ht_b_directory;FST] THEN
  X_GEN_TAC `ctx:int64` THEN MAP_EVERY X_GEN_TAC (tl(striplist dest_pair ht_layout_tm)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_known;ht_types_store;ht_type_fields] THEN
  MAP_EVERY EXISTS_TAC [`types:num->type->bool`;`tb:int64`;`tys:int64 list`] THEN
  ASM_SIMP_TAC[ht_bf_entry] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_B_LAYOUT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_B_CATALOG_MONO THEN EXISTS_TAC `prior:num->type->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_known] THEN MAP_EVERY EXISTS_TAC
      [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_B_RETAIN_ID = prove
 (`!prior old layout us vs types id ty s.
    (!j x. prior j x ==> types j x) /\
    ht_known (ht_add_graph types id ty) old layout us vs s
    ==> ht_known (ht_add_graph prior id ty) old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_add_graph] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC
   [`names:num->string->bool`;`types':num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_b_contract =
 `!layout prior old us vs ds a bs tbl arr n pc stack ra rs p i.
    ht_b_layout layout a bs tbl arr n pc stack rs /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (ht_b_ready layout prior old us vs ds a bs tbl arr n pc stack ra rs p i)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_b_directory (FST layout) ds prior rs p i s /\
          (read RAX s = word 0 \/ ?ty.
            ht_full_type ds us (CONS 98 (MAP val bs)) = SOME ty /\
            ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout (CONS ty us) vs s))
     (ht_b_frame layout stack arr n)`;;

let HT_B_CONTRACT = prove
 (ht_b_contract,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    STRIP_ASSUME_TAC (MATCH_MP HT_B_PREPARE (CONJ g h)))) THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;mk_icomb(`FST:A#B->A`,ht_chn_layout);
      `tb:int64`;`ws:int64 list`;`arr:int64`;`n:num`;`pc:num`;`stack:int64`;`ra:int64`;
      ht_chn_layout;`types:num->type->bool`;`old:num->term->bool`;`us:type list`;`vs:term list`;
      `ds:ht_entry list`;`p:int64`;`rs:(int64#num)list`;`i:num`] HT_BFULL_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ASSUME_TAC o MATCH_MP HT_B_FRAME)) THEN
  REWRITE_TAC[ht_tex_result] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status"))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_frame]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_ready]) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_B_DIRECTORY_CLEAR_ALL) THEN
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
        `CONS (word_add ctx (word 456):int64,24) rs`;
      `ht_b_writes layout stack arr n`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT];
    REMOVE_THEN "status" (DISJ_CASES_THEN2 (fun h -> REWRITE_TAC[h]) STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_B_RETAIN_ID THEN EXISTS_TAC `types:num->type->bool` THEN ASM_REWRITE_TAC[]]);;
