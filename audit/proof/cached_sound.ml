(* Close the extended claim contract with the cached rule checks. *)
needs "../../proof/cached_handler.ml";;

let HT_PASS_SAVED = prove
 (`!pc tos layout classes code cells ends room limit pool ra b x y.
    ht_pass_place pc (word_sub (word_sub tos (word 24)) (word 8)) layout classes code cells ends room limit pool ==>
    !s t. ht_protected (ht_pc_writes (word_sub (word_sub (word_sub tos (word 24)) (word 8)) (word 16)) pool) s t
    ==> ht_drive_saved tos ra b x y s ==> ht_drive_saved tos ra b x y t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pass_place;ht_pass_safe;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "writes") THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN USE_THEN "writes" (fun th ->
    MAP_EVERY EXISTS_TAC [hd(snd(strip_comb(concl th)));`s:x86state`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "writes" (fun th ->
    let writes = hd(snd(strip_comb(concl th))) in
    let lemma = SPECL [writes;`word_sub (word_sub tos (word 24)) (word 8):int64`;
                      `40`;`8`;`32`] HT_CURSOR_SUB in
    MATCH_MP_TAC (REWRITE_RULE[WORD_RULE
     `word_add (word_sub (word_sub tos (word 24)) (word 8)) (word 8):int64 =
      word_sub tos (word 24)`] lemma)) THEN
  ASM_REWRITE_TAC[ARITH]);;

let ht_caching_layout = new_definition
 `ht_caching_layout a bs pc stack layout classes cells ends room limit pool code <=>
    ht_queue_boot a bs layout pc stack classes
     (ht_pc_areas (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
        cells ends room limit pool) /\
    ht_proof_place layout pc stack cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_pass_place pc (word_sub (word_sub stack (word 24)) (word 8)) layout classes code
      cells ends room limit pool`;;

let ht_caching_sound_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit pool code tail.
    ht_caching_layout a bs pc stack layout classes cells ends room limit pool code /\
    code = APPEND ht_precache_mc tail /\ (!k. k < 256 ==> ht_cached_validator tail k)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_claims_blank (FST layout) pc cells ends room limit code s /\
           ht_projection_blank pool s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_CACHING_SOUND = prove
 (ht_caching_sound_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_caching_layout] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_pass_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_pass_place`)) THEN
  let pool = mk_var("pool",type_of ht_projection_tm) in
  let areas = list_mk_comb(`ht_pc_areas`,
    [`word_sub (word_sub stack (word 24)) (word 8):int64`;ht_t_ctx;
      `cells:int64`;`ends:int64`;`room:num`;`limit:num`;pool]) in
  MATCH_MP_TAC (INST [areas,`areas:(int64#num)list`] (SPEC_ALL HT_LINK_PREFIX)) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC HT_PC_CLOSE THEN EXISTS_TAC `tail:byte list` THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC (INST [`stack:int64`,`tos:int64`] (SPEC_ALL HT_T_SAVED));
    MATCH_MP_TAC (INST [`stack:int64`,`tos:int64`] (SPEC_ALL HT_PASS_SAVED))] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let ht_cached_validator_mc = new_definition
 `ht_cached_validator_mc = APPEND ht_precache_mc ht_cached_tail_mc`;;

let HT_CACHED_SOUND =
  GEN_ALL(REWRITE_RULE[GSYM ht_cached_validator_mc;HT_CACHED_TAIL]
    (INST [`APPEND ht_precache_mc ht_cached_tail_mc`,`code:byte list`;
           `ht_cached_tail_mc`,`tail:byte list`] (SPEC_ALL HT_CACHING_SOUND)));;
