(* The outer adapter sees one stack range, a row buffer, an ID
   array and the type builder's writes. No permission to write the
   proof store or the input. *)
needs "../../proof/ajoin_code.ml";;
needs "../../proof/write_regions.ml";;

let ht_aj_work = new_definition
 `ht_aj_work stack buf arr k =
    [(word_sub stack (word 3145808):int64,3145808);(buf:int64,16*k);(arr:int64,8*k)]`;;

let ht_aj_writes = new_definition
 `ht_aj_writes layout stack buf arr k =
    APPEND (ht_aj_work stack buf arr k) (ht_chn_writes layout (word_sub stack (word 32)))`;;

let ht_aj_site = new_definition
 `ht_aj_site pc stack a bs tbl ctx layout buf arr k <=>
    ht_aj_room pc stack a bs tbl ctx buf k /\ ht_space layout /\ ctx = FST layout /\
    ht_chn_site layout (((pc+836)+717)+27) (word_sub stack (word 32)) /\
    PAIRWISE nonoverlapping (ht_aj_work stack buf arr k) /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_aj_work stack buf arr k) /\
    ALLPAIRS nonoverlapping [(word pc,1965);(stack,8);(a,LENGTH bs)]
      (ht_aj_writes layout stack buf arr k) /\
    ALLPAIRS nonoverlapping [(buf,16*k);(arr,8*k);(word_sub stack (word 32),32)]
      (ht_chn_writes layout (word_sub stack (word 32)))`;;

let HT_AJ_STACK = prove
 (`!stack buf arr k.
    ht_subwrites [(word_sub stack (word 16),16)] (ht_aj_work stack buf arr k) /\
    ht_subwrites (ht_ai_writes (word_sub stack (word 16)) buf k) (ht_aj_work stack buf arr k) /\
    ht_subwrites [(word_sub stack (word 8),8)] (ht_aj_work stack buf arr k) /\
    ht_subwrites [(word_sub (word_sub stack (word 8)) (word 3145800),3145800)] (ht_aj_work stack buf arr k)`,
  REWRITE_TAC[ht_subwrites;FORALL_PAIR_THM;ht_aj_work;ht_ai_writes;ALL] THEN
  REPEAT STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;NONOVERLAPPING_TAC]);;

let HT_AJ_ARGSPACE = prove
 (`!stack buf arr k n. n <= k ==>
    ht_subwrites (ht_av_writes (word_sub (word_sub stack (word 8)) (word 24)) arr n)
                 (ht_aj_work stack buf arr k)`,
  REWRITE_TAC[ht_subwrites;FORALL_PAIR_THM;ht_aj_work;ht_av_writes;ALL] THEN
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_AJ_PARAMS_FRAME = prove
 (`!layout stack buf arr k n. n <= k ==>
    ht_subwrites (ht_pa_writes layout (word_sub stack (word 8)) arr n)
                 (ht_aj_writes layout stack buf arr k)`,
  REWRITE_TAC[ht_subwrites;FORALL_PAIR_THM;ht_aj_work;ht_aj_writes;ht_pa_writes;ht_pa_vector;
    ht_av_writes;ALL_APPEND;ALL;WORD_RULE
      `word_sub (word_sub (x:int64) (word 8)) (word 24) = word_sub x (word 32)`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_AJ_REGION = prove
 (`!layout stack buf arr k.
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_aj_work stack buf arr k) ==>
    ht_known_clear layout [(word_sub (word_sub stack (word 8)) (word 3145800),3145800)] /\
    ALLPAIRS nonoverlapping (ht_regions layout) [(word_sub stack (word 16),16)] /\
    ALLPAIRS nonoverlapping (ht_regions layout) [(word_sub stack (word 8),8)] /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_ai_writes (word_sub stack (word 16)) buf k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_ASSUME_TAC (SPEC_ALL HT_AJ_STACK) THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC HT_REGIONS_CLEAR) THEN
  MATCH_MP_TAC HT_SUBWRITES_PAIRS THEN EXISTS_TAC `ht_aj_work stack buf arr k` THEN ASM_REWRITE_TAC[]);;

let HT_AJ_PARAM_SITE = prove
 (`!pc stack a bs tbl ctx layout buf arr k i xs n.
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    i + LENGTH xs <= LENGTH bs /\ 3+n <= k ==>
    ht_pa_site (pc+836) (word_sub stack (word 8)) arr layout
      (word_add a (word i)) xs (word_add buf (word 48)) n`,
  REWRITE_TAC[ht_aj_site;ht_aj_room;ht_ai_room] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_REGION) THEN
  SUBGOAL_THEN `ht_known_clear layout
    (ht_av_writes (word_sub (word_sub stack (word 8)) (word 24)) arr n)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_REGIONS_CLEAR THEN MATCH_MP_TAC HT_SUBWRITES_PAIRS THEN
    EXISTS_TAC `ht_aj_work stack buf arr k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AJ_ARGSPACE THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let offset = WORD_RULE `word_sub (word_sub (x:int64) (word 8)) (word 24) = word_sub x (word 32)` in
  RULE_ASSUM_TAC (REWRITE_RULE[ht_aj_writes;ht_aj_work;ALLPAIRS;ALL_APPEND;PAIRWISE;ALL;offset]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_pa_site;ht_av_site;ht_chn_room;ht_pa_vector;ALLPAIRS;ALL_APPEND;offset] THEN
  REWRITE_TAC[ht_av_writes;ALL] THEN REPEAT CONJ_TAC THEN
  TRY NONOVERLAPPING_TAC THEN TRY ASM_ARITH_TAC THENL
   [ONCE_REWRITE_TAC[WORD_RULE `(arr:int64) = word_add arr (word 0)`] THEN
    MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `8*k`;
    REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `1965`;
    REWRITE_TAC[WORD_RULE `word_sub (word_sub (x:int64) (word 8)) (word 16) =
                              word_add (word_sub x (word 32)) (word 8)`] THEN
    MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `32`] THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;
