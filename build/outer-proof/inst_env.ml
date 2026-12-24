(* The physical return address remains pc+54. Only the claim code,
   target test and validator have moved by 568 bytes. *)
needs "../outer-proof/inst_fallback.ml";;
needs "../outer-proof/cached_memory.ml";;

let ht_ic_env = new_definition
 `ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s <=>
    read RBX s = FST layout /\ ht_tail_span q rest s /\
    read (memory :> bytes64 stack) s = word(pc+54) /\
    ht_i_fixed pc (FST layout) classes base cap s /\
    ht_decls layout tys tms s /\ keep s /\
    bytes_loaded s (word(pc+5990)) ht_claims_mc /\
    bytes_loaded s (word(pc+6622)) ht_target_mc /\
    bytes_loaded s (word(pc+7007)) code /\
    read (memory :> bytes64 (word_add (FST layout) (word 184))) s = cells /\
    read (memory :> bytes64 (word_add (FST layout) (word 192))) s = word room /\
    read (memory :> bytes64 (word_add (FST layout) (word 200))) s = ends /\
    read (memory :> bytes64 (word_add (FST layout) (word 208))) s = word limit`;;

let ht_ic_safe = new_definition
 `ht_ic_safe pc stack layout classes code writes <=>
    let ctx = FST layout in
    ht_known_clear layout writes /\
    ht_i_code_clear pc ctx classes writes /\
    ALL (nonoverlapping (word(pc+5990),LENGTH ht_claims_mc)) writes /\
    ALL (nonoverlapping (word(pc+6622),LENGTH ht_target_mc)) writes /\
    ALL (nonoverlapping (word(pc+7007),LENGTH(code:byte list))) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ALL (nonoverlapping (stack,40)) writes`;;

let ht_ic_place = new_definition
 `ht_ic_place pc stack layout classes code cells ends room limit <=>
    ht_t_place (pc+568) stack layout classes code cells ends room limit /\
    ht_ic_safe pc stack layout classes code (ht_t_writes stack (FST layout) cells ends room limit)`;;

let ht_ic_setup = new_definition
 `ht_ic_setup pc stack layout classes code cells ends room limit keep q rest <=>
    ht_ic_place pc stack layout classes code cells ends room limit /\
    ht_t_span stack layout cells ends room limit q rest /\
    (!u v. ht_protected (ht_t_writes stack (FST layout) cells ends room limit) u v ==>
           keep u ==> keep v)`;;

let ht_ic_keep_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms s t writes.
    ht_ic_safe pc stack layout classes code writes /\
    ALL (nonoverlapping (q,LENGTH rest)) writes /\
    (!u v. ht_protected writes u v ==> keep u ==> keep v) /\
    ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
    ht_claim_regs s t /\ ht_protected writes s t
    ==> ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms t`;;

let HT_IC_KEEP = prove
 (ht_ic_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ic_safe;LET_DEF;LET_END_DEF;ht_ic_env;ht_tail_span;
        ht_claim_regs;bytes_loaded;GSYM ht_input] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o el 3 o CONJUNCTS o REWRITE_RULE[ht_i_code_clear] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_i_code_clear`)) THEN
  MP_TAC (SPECL [ht_t_ctx;`stack:int64`;`writes:(int64#num)list`;`s:x86state`;`t:x86state`] HT_T_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HT_I_FIXED_KEEP; MATCH_MP_TAC HT_PASS_DECLS;
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP th h))) THEN
    ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  TRY (MATCH_MP_TAC HT_PROTECTED_INPUT) THEN
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_exists w in
    EXISTS_TAC (if type_of v = `:x86state` then `s:x86state` else `writes:(int64#num)list`))) THEN
  ASM_REWRITE_TAC[]);;

let HT_IC_FRAME = prove
 (`!pc stack layout classes code cells ends room limit base cap keep q rest tys tms s t.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
    ht_claim_regs s t /\ ht_protected (ht_t_writes stack (FST layout) cells ends room limit) s t
    ==> ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms t`,
  REWRITE_TAC[ht_ic_setup;ht_ic_place] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_IC_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;vsubst [ht_t_ctx,`ctx:int64`] `ht_t_writes stack ctx cells ends room limit`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_SPAN_CLEAR THEN ASM_REWRITE_TAC[]);;
