(* The named stores, projection, archive and other internal tables occupy
   disjoint subranges of the single mapping, for every width selected by
   reserve.S. Keep the 152-byte header and the 360 remaining context bytes
   separate. The archive and projection headers sit inside the latter. *)
needs "../../proof/reserve_entry.ml";;

let ht_arena_blocks = new_definition
 `ht_arena_blocks ctx cap =
    APPEND (ht_regions (ht_reserve_layout ctx cap))
    (APPEND (TL (ht_proof_regions ctx (ht_reserve_region ctx 26) (ht_reserve_region ctx 30)
                    (2 EXP 29) (2 EXP 29)))
    (APPEND (TL (ht_projection_regions (ht_reserve_pool ctx cap)))
      [(word_add ctx (word 152),360);
       (ht_reserve_region ctx 49,8*2 EXP 29);
       (ht_reserve_region ctx 53,16*0xffffff);
       (ht_reserve_region ctx 54,8*2 EXP 28);
       (ht_reserve_region ctx 56,8*16777216);
       (ht_reserve_region ctx 57,8*16777216);
       (word_sub (ht_reserve_region ctx 59) (word(32*2 EXP 20)),32*SUC(2 EXP 20));
       (word_sub (ht_reserve_region ctx 60) (word(64*2 EXP 20)),64*2 EXP 20)]))`;;

let HT_ARENA_CAP = prove
 (`!size. ht_reserve_cap size < 2 EXP 29`,
  REWRITE_TAC[ht_reserve_cap] THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_ARENA_GAP = prove
 (`!ctx:int64. !i m j n.
    (i + m <= j /\ j + n <= 60*2 EXP 30 \/ j+n <= i /\ i+m <= 60*2 EXP 30) ==>
    nonoverlapping (word_add ctx (word i),m) (word_add ctx (word j),n)`,
  REWRITE_TAC[nonoverlapping] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_BOTH THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

let HT_ARENA_FITS = prove
 (`!ctx:int64. !i m. i+m <= 60*2 EXP 30 ==>
    contained (word_add ctx (word i),m) (ctx,60*2 EXP 30)`,
  REWRITE_TAC[CONTAINED_QFREE;WORD_RULE `word_sub (word_add c x) c:int64 = x`] THEN
  REPEAT GEN_TAC THEN MP_TAC(MATCH_MP (SPECL [`i:num`;`i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))
    (SPEC `i:num` LE_REFL)) THEN REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let HT_ARENA_BOUNDS = prove
 (`!ctx cap. cap < 2 EXP 29 ==>
    PAIRWISE nonoverlapping (ht_arena_blocks ctx cap) /\
    ALL (\r. contained r (ctx,60*2 EXP 30)) (ht_arena_blocks ctx cap)`,
  let gap = REWRITE_RULE[WORD_ADD_0] (SPECL [`ctx:int64`;`0`] HT_ARENA_GAP) in
  let fits = REWRITE_RULE[WORD_ADD_0] (SPECL [`ctx:int64`;`0`] HT_ARENA_FITS) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_arena_blocks;ht_reserve_layout;ht_regions;ht_proof_regions;
    ht_projection_regions;ht_reserve_pool;TL;APPEND;ht_reserve_region;
    WORD_RULE `word_sub (word_add c (word(59*1073741824))) (word(32*2 EXP 20)):int64 =
               word_add c (word 63317213184)`;
    WORD_RULE `word_sub (word_add c (word(60*1073741824))) (word(64*2 EXP 20)):int64 =
               word_add c (word 64357400576)`;PAIRWISE;ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC HT_ARENA_GAP;MATCH_MP_TAC gap;
         MATCH_MP_TAC HT_ARENA_FITS;MATCH_MP_TAC fits] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let HT_ARENA_SPACE = prove
 (`!ctx size. ht_space (ht_reserve_layout ctx (ht_reserve_cap size))`,
  REPEAT GEN_TAC THEN
  MP_TAC(MATCH_MP (SPEC `ctx:int64` HT_ARENA_BOUNDS) (SPEC `size:int64` HT_ARENA_CAP)) THEN
  REWRITE_TAC[ht_arena_blocks;PAIRWISE_APPEND;ht_reserve_layout;ht_space] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `size:int64` HT_ARENA_CAP) THEN ARITH_TAC);;
