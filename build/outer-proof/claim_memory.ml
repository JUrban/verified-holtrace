(* The combined footprint of the t handler, relative to its entry RSP.
   The queue header is writable, the following four pointers and bounds
   and the declarations are read-only. *)
needs "../outer-proof/validate_call.ml";;

let ht_t_writes = new_definition
 `ht_t_writes (stack:int64) (ctx:int64) (cells:int64) (ends:int64) room limit =
   [(word_sub stack (word 96),96);(word_add ctx (word 152),32);
    (cells,8*room);(ends,8*(limit+1))]`;;

let HT_T_DECLS = prove
 (`!layout stack cells ends room limit us vs s t.
    ALLPAIRS nonoverlapping (ht_regions layout)
      (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_decls layout us vs s /\
    ht_protected (ht_t_writes stack (FST layout) cells ends room limit) s t ==>
    ht_decls layout us vs t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_decls;ht_regions;FST;ALLPAIRS;ALL;ht_t_writes] THEN
  X_GEN_TAC `ctx:int64` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`ht_t_writes stack ctx cells ends room limit`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL;ht_t_writes] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_T_PARSE = prove
 (`!stack ctx cells ends used room limit s t.
    used <= room /\ ht_protected (ht_parse_writes stack (word_add cells (word(8*used))) (room-used)) s t
    ==> ht_protected (ht_t_writes stack ctx cells ends room limit) s t`,
  REWRITE_TAC[ht_protected;ht_parse_writes;ht_t_writes;ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_T_READY = prove
 (`!stack ctx cells ends n room limit s t.
    n < limit /\ ht_protected (ht_ready_writes stack ends n) s t
    ==> ht_protected (ht_t_writes stack ctx cells ends room limit) s t`,
  REWRITE_TAC[ht_protected;ht_ready_writes;ht_t_writes;ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_T_CHANGE = prove
 (`!stack ctx cells ends room limit s t.
    ht_protected (ht_claim_changes ctx) s t
    ==> ht_protected (ht_t_writes stack ctx cells ends room limit) s t`,
  REWRITE_TAC[ht_protected;ht_claim_changes;ht_t_writes;ALL] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_t_safe = new_definition
 `ht_t_safe pc stack layout classes code cells ends room limit <=>
    let ctx = FST layout in
    let writes = ht_t_writes stack ctx cells ends room limit in
    ALLPAIRS nonoverlapping (ht_regions layout) writes /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ALL (nonoverlapping (word(pc+5422),LENGTH ht_claims_mc)) writes /\
    ALL (nonoverlapping (word(pc+6054),LENGTH ht_target_mc)) writes /\
    ALL (nonoverlapping (word(pc+6439),LENGTH (code:byte list))) writes /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ALL (nonoverlapping (stack,40)) writes`;;

let ht_t_env = new_definition
 `ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s <=>
    read RBX s = FST layout /\ ht_tail_span q rest s /\
    read (memory :> bytes64 stack) s = word(pc+54) /\
    ht_static pc classes s /\ ht_decls layout tys tms s /\ keep s /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
    bytes_loaded s (word(pc+5422)) ht_claims_mc /\
    bytes_loaded s (word(pc+6054)) ht_target_mc /\
    bytes_loaded s (word(pc+6439)) code /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
    read (memory :> bytes64 (word_add (FST layout) (word 184))) s = cells /\
    read (memory :> bytes64 (word_add (FST layout) (word 192))) s = word room /\
    read (memory :> bytes64 (word_add (FST layout) (word 200))) s = ends /\
    read (memory :> bytes64 (word_add (FST layout) (word 208))) s = word limit`;;

let HT_T_FIELDS = prove
 (`!ctx stack writes s t.
    ht_protected writes s t /\ ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ALL (nonoverlapping (stack,40)) writes ==>
    read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s /\
    read (memory :> bytes64 (word_add ctx (word 144))) t =
      read (memory :> bytes64 (word_add ctx (word 144))) s /\
    read (memory :> bytes64 (word_add ctx (word 184))) t =
      read (memory :> bytes64 (word_add ctx (word 184))) s /\
    read (memory :> bytes64 (word_add ctx (word 192))) t =
      read (memory :> bytes64 (word_add ctx (word 192))) s /\
    read (memory :> bytes64 (word_add ctx (word 200))) t =
      read (memory :> bytes64 (word_add ctx (word 200))) s /\
    read (memory :> bytes64 (word_add ctx (word 208))) t =
      read (memory :> bytes64 (word_add ctx (word 208))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let protect,regions = CONJ_PAIR th in
    let get h i = SPEC i (REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS (CONJ protect h))) in
    let ptrs = CONJUNCTS regions in
    MAP_EVERY MP_TAC ([get (hd ptrs) `0`;get (last ptrs) `0`] @
       map (get (el 1 ptrs)) [`0`;`8`;`16`;`24`])) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_t_keep_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms s t.
    ht_t_safe pc stack layout classes code cells ends room limit /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_t_writes stack (FST layout) cells ends room limit) /\
    (!u v. ht_protected (ht_t_writes stack (FST layout) cells ends room limit) u v ==>
           keep u ==> keep v) /\
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    ht_claim_regs s t /\ ht_protected (ht_t_writes stack (FST layout) cells ends room limit) s t
    ==> ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms t`;;

let HT_T_KEEP = prove
 (ht_t_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_t_safe;LET_DEF;LET_END_DEF;ht_t_env;ht_tail_span;
        ht_claim_regs;bytes_loaded;GSYM ht_input] THEN STRIP_TAC THEN
  let ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm)) in
  let writes = vsubst [ctx,`ctx:int64`] `ht_t_writes stack ctx cells ends room limit` in
  MP_TAC (SPECL [ctx;`stack:int64`;writes;`s:x86state`;`t:x86state`] HT_T_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HT_KEEP_STATIC; MATCH_MP_TAC HT_T_DECLS;
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP th h))) THEN
    ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  TRY (MATCH_MP_TAC HT_PROTECTED_INPUT) THEN
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_exists w in
    let x = if type_of v = type_of writes then writes else v in EXISTS_TAC x)) THEN
  ASM_REWRITE_TAC[]);;
