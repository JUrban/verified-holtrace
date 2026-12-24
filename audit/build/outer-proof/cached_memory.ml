(* The projection step operates below both return addresses. Neither the
   pending claim nor the archive may alias projection memory or scratch. *)
needs "../outer-proof/cached_link.ml";;

let ht_pass_safe = new_definition
 `ht_pass_safe pc stack layout classes code cells ends room limit writes <=>
    let ctx = FST layout in
    ht_known_clear layout writes /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ht_proof_clear ctx pc cells ends room limit code writes /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 152),32)) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ALL (nonoverlapping (word_sub stack (word 16),16)) writes /\
    ALL (nonoverlapping (stack,40)) writes`;;

let HT_PASS_DECLS = prove
 (`!layout us vs writes s t.
    ht_decls layout us vs s /\ ht_protected writes s t /\ ht_known_clear layout writes ==>
    ht_decls layout us vs t`,
  REWRITE_TAC[GSYM HT_KNOWN_EMPTY] THEN MESON_TAC[HT_KNOWN_KEEP]);;

let ht_pass_keep_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms s t writes.
    ht_pass_safe pc stack layout classes code cells ends room limit writes /\
    ALL (nonoverlapping (q,LENGTH rest)) writes /\
    (!u v. ht_protected writes u v ==>
           keep u ==> keep v) /\
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    ht_claim_regs s t /\ ht_protected writes s t
    ==> ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms t`;;

let HT_PASS_KEEP = prove
 (ht_pass_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pass_safe;ht_proof_clear;LET_DEF;LET_END_DEF;ht_t_env;ht_tail_span;
        ht_claim_regs;bytes_loaded;GSYM ht_input] THEN STRIP_TAC THEN
  let ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm)) in
  let writes = `writes:(int64#num)list` in
  MP_TAC (SPECL [ctx;`stack:int64`;writes;`s:x86state`;`t:x86state`] HT_T_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HT_KEEP_STATIC; MATCH_MP_TAC HT_PASS_DECLS;
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP th h))) THEN
    ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  TRY (MATCH_MP_TAC HT_PROTECTED_INPUT) THEN
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_exists w in
    let x = if type_of v = type_of writes then writes else v in EXISTS_TAC x)) THEN
  ASM_REWRITE_TAC[]);;

let HT_PASS_STACK = prove
 (`!stack writes s t.
    ht_protected writes s t /\ ALL (nonoverlapping (word_sub stack (word 16),16)) writes ==>
    read (memory :> bytes64 (word_sub stack (word 16))) t =
      read (memory :> bytes64 (word_sub stack (word 16))) s /\
    read (memory :> bytes64 (word_sub stack (word 8))) t =
      read (memory :> bytes64 (word_sub stack (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let h = REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS th) in
    MP_TAC(SPEC `0` h) THEN MP_TAC(SPEC `8` h)) THEN
  REWRITE_TAC[WORD_ADD_0;WORD_RULE
    `word_add (word_sub x (word 16)) (word 8):int64 = word_sub x (word 8)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_pass_frame_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending h p s t writes.
    ht_pass_safe pc stack layout classes code cells ends room limit writes /\
    ALL (nonoverlapping (q,LENGTH rest)) writes /\
    (!u v. ht_protected writes u v ==> keep u ==> keep v) /\
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
    ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s /\
    ht_claim_regs s t /\ ht_protected writes s t
    ==> ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms t /\
        ht_stash (FST layout) (tys,tms,db,ns,pending) [] t /\
        ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) t /\
        read (memory :> bytes64 (word_sub stack (word 16))) t =
          read (memory :> bytes64 (word_sub stack (word 16))) s /\
        read (memory :> bytes64 (word_sub stack (word 8))) t =
          read (memory :> bytes64 (word_sub stack (word 8))) s`;;

let HT_PASS_FRAME = prove
 (ht_pass_frame_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_PASS_KEEP) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_pass_safe;ht_proof_clear;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_pass_safe`)) THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_STASH_MEMORY;
    CONJ_TAC THENL [MATCH_MP_TAC HT_STORE_KEEP;MATCH_MP_TAC HT_PASS_STACK]] THEN
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_exists w in
    EXISTS_TAC (if type_of v = `:x86state` then `s:x86state` else `writes:(int64#num)list`))) THEN
  ASM_REWRITE_TAC[]);;
