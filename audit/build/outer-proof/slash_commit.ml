(* The read-only header fields identify a separate label dictionary.
   Its suffixes need not be names of theorems. *)
needs "../outer-proof/slash_save.ml";;
needs "../outer-proof/claim_parse.ml";;

let ht_label_fields = new_definition
 `ht_label_fields ctx base cap heads ids s <=>
    read (memory :> bytes64 (word_add ctx (word 312))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 328))) s = word cap /\
    read (memory :> bytes64 (word_add ctx (word 336))) s = heads /\
    read (memory :> bytes64 (word_add ctx (word 344))) s = ids`;;

let ht_labels = new_definition
 `ht_labels ctx base cap heads ids ns s <=>
    ht_label_fields ctx base cap heads ids s /\
    ?names ks. ht_graph ht_namekey names ks /\
      ht_dictionary (ht_hash cap) cap base heads (2 EXP 28) ks s /\
      read (memory :> bytes64 (word_add ctx (word 320))) s = word(LENGTH ks) /\
      ht_marked names ids cap ns s`;;

let ht_mark_writes = new_definition
 `ht_mark_writes ctx ids j =
     [(word_add ctx (word 320):int64,8); (word_add ids (word (8*j)):int64,8)]`;;

let HT_SLASH_SAVE_EFFECT = prove
 (`!ctx ids j s t.
    ht_slash_save_frame ctx ids j s t ==>
    ht_claim_regs s t /\ ht_protected (ht_mark_writes ctx ids j) s t`,
  REWRITE_TAC[ht_slash_save_frame;ht_claim_regs;ht_mark_writes] THEN
  REPEAT GEN_TAC THEN REPEAT (MATCH_MP_TAC (TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
    CONJ_TAC THENL [HT_READ_FRAME_TAC;ALL_TAC]) THEN HT_PROTECT_TAC);;

let HT_LABEL_FIELDS_KEEP = prove
 (`!ctx base cap heads ids s t writes.
    ht_label_fields ctx base cap heads ids s /\ ht_protected writes s t /\
    ALL (nonoverlapping (word_add ctx (word 312),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 328),24)) writes ==>
    ht_label_fields ctx base cap heads ids t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_label_fields] THEN STRIP_TAC THEN
  let get a n =
    REWRITE_RULE[ht_same_words] (MATCH_MP (SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;
      a;n] HT_PROTECTED_WORDS)
      (CONJ (ASSUME `ht_protected writes s t`) (ASSUME (vsubst [a,`a:int64`;n,`n:num`]
        `ALL (nonoverlapping (a:int64,n)) writes`)))) in
  MP_TAC(SPEC `0` (get `word_add ctx (word 312):int64` `8`)) THEN
  MAP_EVERY (MP_TAC o C SPEC (get `word_add ctx (word 328):int64` `24`)) [`0`;`8`;`16`] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_MESON_TAC[]);;

let ht_label_space = new_definition
 `ht_label_space ctx base cap heads ids <=>
    cap < 2 EXP 31 /\
    nonoverlapping (ctx:int64,352) (ids:int64,8*(cap+1)) /\
    nonoverlapping (base:int64,16*cap) (heads:int64,8*2 EXP 28) /\
    ALLPAIRS nonoverlapping [(ctx,352);(ids,8*(cap+1))]
      [(base,16*cap);(heads,8*2 EXP 28)]`;;

let ht_label_after_spec =
 `!ctx base cap heads ids ns s t names ks j x text i.
    ht_label_space ctx base cap heads ids /\ ht_label_fields ctx base cap heads ids s /\
    ht_graph ht_namekey names ks /\ ht_dictionary (ht_hash cap) cap base heads (2 EXP 28) ks s /\
    ht_marked names ids cap ns s /\ ht_symbol x = SOME text /\ names j text /\
    i + 1 < 2 EXP 64 /\ ht_mark ids j s = word 0 /\
    ht_protected (ht_mark_writes ctx ids j) s t /\
    read (memory :> bytes64 (word_add ctx (word 320))) t = word(LENGTH ks) /\
    ht_mark ids j t = word(i+1) ==>
    ~(MEM x ns) /\ ht_labels ctx base cap heads ids (CONS x ns) t`;;

let HT_LABEL_AFTER = prove
 (ht_label_after_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_label_space;ALLPAIRS;ALL;ht_mark_writes] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j <= cap` ASSUME_TAC THENL
   [FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
      STRIP_ASSUME_TAC(MATCH_MP HT_GRAPH_BOUND (CONJ th h)))) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
      check (fun th -> is_comb(concl th) && fst(strip_comb(concl th)) = `ht_dictionary`)) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_MARK_FRESH) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  let writes = `[(word_add ctx (word 320):int64,8); (word_add ids (word (8*j)),8)]` in
  REWRITE_TAC[ht_labels] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_LABEL_FIELDS_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;writes] THEN
    ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ks:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_DICTIONARY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC writes THEN
    ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
    MATCH_MP_TAC (SPEC_ALL HT_MARK_PUSH) THEN ASM_REWRITE_TAC[]]);;

let HT_LABEL_BOUND = prove
 (`!names ks zs cap base heads s.
     ht_symbol_post names (ks:int64 list) (zs:byte list) cap base heads s ==> val(read RAX s) <= cap`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_symbol_post] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_GRAPH_BOUND (CONJ th h)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dictionary] o
    check (fun th -> is_comb(concl th) && fst(strip_comb(concl th)) = `ht_dictionary`)) THEN
  ASM_ARITH_TAC);;

let ht_slash_commit_spec =
 `!pc stack ctx ids cap ra i names ks zs base heads ns.
    ht_label_space ctx base cap heads ids /\ i + 1 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(stack,8)]
      [(ctx,352);(ids,8*(cap+1))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_slash_mc /\ read RIP s = word(pc+72) /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RCX s = word i /\
           ht_label_fields ctx base cap heads ids s /\ ht_marked names ids cap ns s /\
           ht_symbol_post names (ks:int64 list) (zs:byte list) cap base heads s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ ~(zs = []) /\
            ~(MEM (MAP val zs) ns) /\ ht_labels ctx base cap heads ids (CONS (MAP val zs) ns) s))
      (\s t. ht_claim_regs s t /\
        ht_protected [(word_add ctx (word 320),8);(ids,8*(cap+1))] s t)`;;

let HT_SLASH_COMMIT = prove
 (ht_slash_commit_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_LABEL_BOUND) THEN
  let j = `val(read RAX s)` in
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ids:int64`;`cap:num`;`ra:int64`;
    `i:num`;j;`val(read RDX s)`;`ht_mark ids (val(read RAX s)) s`] HT_SLASH_SAVE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_label_space] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_label_space`)) THEN
    ASM_REWRITE_TAC[GSYM DIMINDEX_64;VAL_BOUND];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_VAL] THEN ASM_MESON_TAC[ht_label_fields];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ret"))) (STRIP_ASSUME_TAC o MATCH_MP HT_SLASH_SAVE_EFFECT)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  SUBGOAL_THEN `ht_protected [(word_add ctx (word 320),8);(ids,8*(cap+1))] s t` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_mark_writes;ht_protected;ALL] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_protected`)) THEN
    REWRITE_TAC[ht_protected;ALL] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(read RAX s) <= cap` THEN SPEC_TAC(j,`k:num`) THEN
    GEN_TAC THEN DISCH_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "ret" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  UNDISCH_TAC `ht_symbol_post names (ks:int64 list) (zs:byte list) cap base heads s` THEN
  ASM_REWRITE_TAC[ht_symbol_post] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ht_symbol (MAP val ([]:byte list)) = SOME text` THEN
    REWRITE_TAC[HT_SYMBOL_BYTES;option_DISTINCT];ALL_TAC] THEN
  MP_TAC(SPECL [`ctx:int64`;`base:int64`;`cap:num`;`heads:int64`;`ids:int64`;`ns:(num list)list`;
     `s:x86state`;`t:x86state`;`names':num->string->bool`;`ks':int64 list`;`val(read RAX s)`;
     `MAP val (zs:byte list)`;`text:string`;`i:num`] HT_LABEL_AFTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MARKED_KEEP THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[ht_same_words];
    SIMP_TAC[]]);;
