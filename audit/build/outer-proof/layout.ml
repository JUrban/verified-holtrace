(* The reserved context covers 152 bytes. The last eight contain the
   read-only table pointer. The driver also keeps the suffix in R12/R13. *)
needs "../outer-proof/known.ml";;

let ht_regions = new_definition
 `ht_regions (ctx:int64,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) =
   [(ctx,152);(nb,16*nc);(nh,8*(2 EXP 28));(tybase,16*tc);(th,8*(2 EXP 28));
    (tb,8*tymax);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]`;;

let ht_space = new_definition
 `ht_space (ctx:int64,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) <=>
    nc < 2 EXP 31 /\ tc < 2 EXP 31 /\ cap < 2 EXP 31 /\
    tymax <= 2 EXP 61 /\ slots <= 2 EXP 61 /\
    PAIRWISE nonoverlapping
      (ht_regions (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots))`;;

let ht_wrapper_space = new_definition
 `ht_wrapper_space layout code pc stack a bs classes <=>
    ht_space layout /\ LENGTH (bs:byte list) < 2 EXP 64 - 1 /\
    ALL (nonoverlapping (word_sub stack (word 216),216))
      [(word pc,LENGTH (code:byte list));(a,LENGTH bs);(classes,512)] /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH code);(word_sub stack (word 216),224);(a,LENGTH bs);(classes,512)]
      (ht_regions layout)`;;

let ht_writable = new_definition
 `ht_writable (ctx:int64,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) stack =
   [(word_sub stack (word 216),216);(ctx,144);
    (nb,16*nc);(nh,8*(2 EXP 28));(tybase,16*tc);(th,8*(2 EXP 28));
    (tb,8*tymax);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]`;;

let ht_wrapper_frame = new_definition
 `ht_wrapper_frame layout stack s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected (ht_writable layout stack) s t`;;

let HT_READ_FRAME_TAC =
  REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THEN
  CONV_TAC (LAND_CONV (DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN REFL_TAC;;

let ht_layout_tm =
 `(ctx:int64,nb:int64,nc:num,nh:int64,tybase:int64,tc:num,th:int64,tb:int64,
   tymax:num,base:int64,cap:num,heads:int64,mb:int64,slots:num)`;;

let ht_layout_frame th rename =
  let frame = vsubst rename (rand(snd(dest_imp(concl(SPEC_ALL th))))) in
  let statement = vsubst [frame,`frame:x86state->x86state->bool`;
      ht_layout_tm,mk_var("layout",type_of ht_layout_tm)]
     `!s t. frame s t ==> ht_wrapper_frame layout stack s t` in
  GEN_ALL(prove(statement,
    REWRITE_TAC[ht_wrapper_frame;ht_writable] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC)));;

let ht_layout_types =
 [`tybase:int64`,`base:int64`;`tc:num`,`cap:num`;`th:int64`,`tbl:int64`;
  `tb:int64`,`slots:int64`;`tymax:num`,`limit:num`];;

let HT_WRAPB_FRAME = ht_layout_frame HT_WRAPB ht_layout_types;;

let HT_WRAPA_FRAME = ht_layout_frame HT_WRAPA ht_layout_types;;
let HT_WRAPC_FRAME = ht_layout_frame HT_WRAPC [];;
let HT_WRAPD_FRAME = ht_layout_frame HT_WRAPD [];;
let HT_WRAPE_FRAME = ht_layout_frame HT_WRAPE [];;
let HT_WRAPF_FRAME = ht_layout_frame HT_WRAPF [];;

let ht_wrapper_statement =
 `!prior old ctx nb nc nh tybase tc th tb tymax base cap heads mb slots us vs
    bs a classes pc stack ra.
    ht_wrapper_space (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots)
                     mc pc stack a bs classes
    ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
           ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
           ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us vs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
             ?us' vs'. ht_known prior old (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) us' vs' s /\
                (!db ns pending.
                  ht_advance (CONS octet (MAP val bs)) (us,vs,db,ns,pending) =
                    SOME(us',vs',db,ns,pending))))
      (ht_wrapper_frame (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) stack)`;;

let ht_wrapper_goal mc op =
  vsubst [lhs(concl mc),`mc:byte list`;mk_small_numeral op,`octet:num`] ht_wrapper_statement;;

let ht_layout_b = ht_wrapper_goal ht_wrapb_mc 98;;

let ht_layout_keep_tac th =
  USE_THEN "changes" (fun f ->
    let untouched = MATCH_MP th f in
    let writes = rand(rator(rator(concl untouched))) in
    REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
     MATCH_MP_TAC HT_KEEP_TYPES) THEN
    MAP_EVERY EXISTS_TAC [writes;`s:x86state`] THEN
    ASM_REWRITE_TAC[untouched;ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_layout_call_tac handler args frame =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_known;ht_names_store;ht_types_store;ht_terms_store] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NAMES_STORE) THEN
  REPEAT(FIRST_X_ASSUM (fun th ->
    if fst(dest_const(fst(strip_comb(concl th)))) = "ht_dictionary"
    then MP_TAC (REWRITE_RULE[ht_dictionary] th) THEN STRIP_TAC else failwith "dictionary")) THEN
  ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrapper_space;ht_space;ht_regions;ALLPAIRS;ALL;PAIRWISE]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL ht_type_fields))) THEN STRIP_TAC THEN
  MP_TAC (SPECL args handler) THEN
  REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status"))) (LABEL_TAC "changes")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC frame THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_NAMES_COMMIT]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and"));;

let ht_layout_type_tac names' protected =
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`CONS (ty:type) us`;`vs:term list`] THEN
  CONJ_TAC THENL
   [ALL_TAC;REPEAT GEN_TAC THEN MATCH_MP_TAC HT_ADVANCE_TYPE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_KNOWN_TYPE THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;names';
      `types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ht_layout_keep_tac protected;;

let ht_layout_tail = [`ctx:int64`;`pc:num`;`stack:int64`;`ra:int64`];;

let ht_layout_type_args =
  [`tybase:int64`;`tc:num`;`th:int64`;`tb:int64`;`tys:int64 list`;`tymax:num`] @ ht_layout_tail;;

let HT_LAYOUT_B = prove
 (ht_layout_b,
  ht_layout_call_tac HT_WRAPB
   ([`names:num->string->bool`;`types:num->type->bool`;`us:type list`;`ks:int64 list`;
     `bs:byte list`;`a:int64`;`classes:int64`] @ ht_layout_type_args) HT_WRAPB_FRAME THEN
  ht_layout_type_tac `names:num->string->bool` HT_WRAPB_PROTECTED);;

let HT_LAYOUT_A = prove
 (ht_wrapper_goal ht_wrapa_mc 97,
  ht_layout_call_tac HT_WRAPA
   ([`names:num->string->bool`;`types:num->type->bool`;`us:type list`;`ns:int64 list`;
     `ks:int64 list`;`bs:byte list`;`a:int64`;`nb:int64`;`nc:num`;`nh:int64`] @ ht_layout_type_args)
    HT_WRAPA_FRAME THEN
  ht_layout_type_tac `names':num->string->bool` HT_WRAPA_PROTECTED);;

let ht_layout_term_tac names' protected =
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`us:type list`;`CONS (tm:term) vs`] THEN
  CONJ_TAC THENL
   [ALL_TAC;REPEAT GEN_TAC THEN MATCH_MP_TAC HT_ADVANCE_TERM THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_KNOWN_TERM THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;names';
      `types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ht_layout_keep_tac protected;;

let ht_layout_term_args =
  [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
   `us:type list`;`vs:term list`];;

let ht_layout_sources =
  [`ks:int64 list`;`ts:int64 list`;`bs:byte list`;`a:int64`;`classes:int64`;
   `tb:int64`;`tys:int64 list`];;

let ht_layout_target =
  [`mb:int64`;`tms:int64 list`;`slots:num`;`base:int64`;`cap:num`;`heads:int64`] @ ht_layout_tail;;

let HT_LAYOUT_C = prove
 (ht_wrapper_goal ht_wrapc_mc 99,
  ht_layout_call_tac HT_WRAPC
   (ht_layout_term_args @ ht_layout_sources @ [`tybase:int64`] @ ht_layout_target) HT_WRAPC_FRAME THEN
  ht_layout_term_tac `names:num->string->bool` HT_WRAPC_PROTECTED);;

let HT_LAYOUT_D = prove
 (ht_wrapper_goal ht_wrapd_mc 100,
  ht_layout_call_tac HT_WRAPD
   (ht_layout_term_args @ [`ns:int64 list`] @ ht_layout_sources @
    [`nb:int64`;`nc:num`;`nh:int64`] @ ht_layout_target) HT_WRAPD_FRAME THEN
  ht_layout_term_tac `names':num->string->bool` HT_WRAPD_PROTECTED);;

let ht_layout_binary_tac handler frame protected =
  ht_layout_call_tac handler
   (ht_layout_term_args @ ht_layout_sources @ [`tybase:int64`] @ ht_layout_target) frame THEN
  ht_layout_term_tac `names:num->string->bool` protected;;

let HT_LAYOUT_E = prove
 (ht_wrapper_goal ht_wrape_mc 101,
  ht_layout_binary_tac HT_WRAPE HT_WRAPE_FRAME HT_WRAPE_PROTECTED);;

let HT_LAYOUT_F = prove
 (ht_wrapper_goal ht_wrapf_mc 102,
  ht_layout_binary_tac HT_WRAPF HT_WRAPF_FRAME HT_WRAPF_PROTECTED);;
