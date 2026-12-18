(* The vector routine needs the actual graph at entry. It can therefore
   return IDs that were not yet recorded in the caller's lower bound. *)
needs "../../proof/tvargs_loop.ml";;

let ht_va_tables = new_definition
 `ht_va_tables names types ks
    (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s <=>
    ht_names_store names ctx nb nc nh s /\
    (?nw. ht_type_fields ctx tybase tc th tb tymax (LENGTH ks) nw s) /\
    ht_dictionary (ht_hash tc) tc tybase th (2 EXP 24) ks s /\
    ht_graph (ht_tykey names) types ks`;;

let HT_VA_TABLES_KEEP = prove
 (`!names types ks layout writes s t.
    ht_va_tables names types ks layout s /\ ht_protected writes s t /\ ht_known_clear layout writes
    ==> ht_va_tables names types ks layout t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_va_tables;ht_known_clear] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_NAMES THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_type_regions;ALLPAIRS]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  CONJ_TAC THENL [EXISTS_TAC `nw:num`;ALL_TAC] THEN ht_keep_tac HT_KEEP_TYPE_FIELDS `0`);;

let HT_VA_TABLES = prove
 (`!names types ks ctx nb nc nh tybase tc th tb tymax base cap heads mb slots s.
    ht_va_tables names types ks (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) s /\
    tc < 2 EXP 31 ==>
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tybase /\
    read (memory :> bytes64 (word_add ctx (word 40))) s = word(LENGTH ks) /\
    ht_tf_keys nb tybase names types ks s`,
  REWRITE_TAC[ht_va_tables;ht_names_store;ht_name_fields;ht_type_fields;ht_dictionary;ht_tf_keys] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ns:int64 list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_dh_names] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_GRAPH_FETCH THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`i:int64`;`nb:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_STORAGE_READS THEN EXISTS_TAC `ht_hash nc` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_STORAGE_READS THEN EXISTS_TAC `ht_hash tc` THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let HT_VA_FREEZE = prove
 (`!prior old layout tys tms s.
    ht_known prior old layout tys tms s ==>
    ?names types ks. ht_va_tables names types ks layout s /\
       ht_known types old layout tys tms s /\ (!i ty. prior i ty ==> types i ty)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_va_tables;ht_types_store] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC
    [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `LENGTH(tys':int64 list)` THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`ks:int64 list`;`tys':int64 list`] THEN ASM_REWRITE_TAC[]]);;

let HT_VA_LOWER = prove
 (`!prior types old layout tys tms s i ty.
    ht_known (ht_add_graph types i ty) old layout tys tms s /\
    (!j t. prior j t ==> types j t)
    ==> ht_known (ht_add_graph prior i ty) old layout tys tms s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_add_graph] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types':num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_VA_PREPARE = prove
 (`!pc stack ra arr n layout prior old tys tms s.
    ht_space layout /\ ht_known prior old layout tys tms s /\
    ht_known_clear layout (ht_va_writes stack arr n) /\
    ALL (nonoverlapping (word pc,156)) (ht_va_writes stack arr n) /\
    ALL (nonoverlapping (stack,8)) (ht_va_writes stack arr n) /\
    bytes_loaded s (word pc) ht_tvargs_mc /\ read (memory :> bytes64 stack) s = ra
    ==> ?nb tb names types ks.
       ht_va_site pc stack ra arr n (FST layout) nb tb names types ks s /\
       ht_known types old layout tys tms s /\ (!j ty. prior j ty ==> types j ty)`,
  REWRITE_TAC[FORALL_PAIR_THM;FST;ht_space] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`stack:int64`;`ra:int64`;`arr:int64`;`n:num`] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `names:num->string->bool`
    (X_CHOOSE_THEN `types:num->type->bool` (X_CHOOSE_THEN `ks:int64 list` STRIP_ASSUME_TAC)) o
    MATCH_MP HT_VA_FREEZE) THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`tybase:int64`;`names:num->string->bool`;`types:num->type->bool`;
      `ks:int64 list`] THEN ASM_REWRITE_TAC[ht_va_site] THEN X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;ht_layout_tm;
     `ht_va_writes stack arr n`;`s:x86state`;`t:x86state`] HT_VA_TABLES_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(ISPECL ([`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`] @
     striplist dest_pair ht_layout_tm @ [`t:x86state`]) HT_VA_TABLES) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`ht_va_writes stack arr n`;`s:x86state`;`t:x86state`;`stack:int64`;`8`]
    HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;GSYM ht_input]) THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`ht_va_writes stack arr n`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_TVARGS_EXEC]);;

let ht_va_output = new_definition
 `ht_va_output layout prior old tys tms stack ra arr vs s <=>
    ?types. ht_va_result stack ra arr (LENGTH vs) types vs [] s /\
            ht_known types old layout tys tms s /\ (!j ty. prior j ty ==> types j ty)`;;

let ht_va_contract =
 `!pc stack ra arr layout prior old tys tms vs row a xs.
    ht_space layout /\ ht_known_clear layout (ht_va_writes stack arr (LENGTH vs)) /\
    ALL (nonoverlapping (stack,8)) (ht_va_writes stack arr (LENGTH vs)) /\
    ht_va_room pc stack arr (LENGTH vs) /\ LENGTH xs < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(a,LENGTH xs);(row,16*LENGTH vs)] (ht_va_writes stack arr (LENGTH vs))
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word pc /\
           read (memory :> bytes64 stack) s = ra /\ read RSP s = stack /\
           read RBX s = FST layout /\ read RBP s = arr /\ read R12 s = word(LENGTH vs) /\ read R13 s = row /\
           ht_known prior old layout tys tms s /\ ht_ds_rows a xs vs row s)
      (ht_va_output layout prior old tys tms stack ra arr vs)
      (ht_va_frame stack arr (LENGTH vs))`;;

let HT_VA_CONTRACT = prove
 (ht_va_contract,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_va_room]) THEN
  MP_TAC(INST [`LENGTH(vs:string list)`,`n:num`] (SPEC_ALL HT_VA_PREPARE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`] (SPEC_ALL HT_TVARGS_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_va_output] THEN
  EXISTS_TAC `types:num->type->bool` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`ht_va_writes stack arr (LENGTH(vs:string list))`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_va_frame]) THEN ASM_REWRITE_TAC[]);;
