(* The complete assembly fast path. Status 1 certifies a comparison
   subject to the final capture guard. Status 2 requires checking the
   entire pair with a more general matcher, starting from the returned
   extension. Status 0 permits no subsequent use of the book. *)
needs "../../proof/bin_match_descend.ml";;

let HT_MT_SAME = prove
 (`!ctx st mask b s t. ht_mm_mem ctx st mask b s /\ ht_bin_preserve [] s t
    ==> ht_mm_mem ctx st mask b t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_MM_MEM_KEEP THEN
  MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]);;

let HT_MT_RETURN = prove
 (`!pc stack nodes nt ctx work ra s u st mask es bits live g b p q.
    ht_mt_space pc stack nodes nt ctx work /\ bytes_loaded s (word pc) ht_bin_match_mc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    ht_mt_saved ctx work s u /\
    (read RIP u = word(pc+370) \/
     ?c. ht_mb_extends b c /\ ht_mb_valid es bits mask live g c /\ ht_mm_mem ctx st mask c u /\
         (read RIP u = word(pc+227) \/ read RIP u = word(pc+373) /\ ht_mb_match bits mask g c p q))
    ==> eventually x86
     (\t. (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
           (read RAX t = word 0 \/
            ?c. ht_mb_extends b c /\ ht_mb_valid es bits mask live g c /\ ht_mm_mem ctx st mask c t /\
                (read RAX t = word 2 \/ read RAX t = word 1 /\ ht_mb_match bits mask g c p q))) /\
          ht_bin_preserve [(ctx,1074069568);(work,1073741824)] s t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_match_mc /\ read RSP u = stack /\
                 read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_mt_space;ht_mt_saved;ht_mt_frame;ht_bin_preserve;ALLPAIRS;ALL;
     bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;bytes64;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_BIN_CHAIN_TAC (SPEC_ALL HT_MATCH_FAIL);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_MATCH_RETRY);
    HT_BIN_CHAIN_TAC (SPEC_ALL HT_MATCH_DONE)] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  HT_BIN_HAVE HT_MT_EXIT_FRAME THEN
  (SUBGOAL_THEN `ht_bin_preserve [(ctx,1074069568);(work,1073741824)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN
    ASM_MESON_TAC[ht_mt_saved;ht_mt_frame];ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN
  HT_BIN_HAVE HT_MT_SAME THEN ASM_REWRITE_TAC[]);;

let HT_MT_FINAL_POP = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask c s goal.
    ht_mt_done pc K ctx work st mask [] c s /\
    (!t. K t /\ ht_mm_mem ctx st mask c t /\ read RIP t = word(pc+373) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_mt_done] THEN
  STRIP_TAC THEN ht_mt_unpack THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_MATCH_POP_EMPTY) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LENGTH];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_READ THEN HT_BIN_HAVE HT_MT_SAME THEN ht_mt_finish);;

let ht_bin_match_spec =
 `!pc stack ra nodes nt ctx i j work st mask b es bits table limit leaf n p g var.
    ht_mt_space pc stack nodes nt ctx work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;work] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_mm_mem ctx st mask b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/
           ?c. ht_mb_extends b c /\ ht_mb_valid es bits mask (ht_bin_live 1 n p) g c /\
               ht_mm_mem ctx st mask c t /\
               (read RAX t = word 2 \/ read RAX t = word 1 /\ ht_mb_match bits mask g c (g i) (g j))))
     (ht_bin_preserve [(ctx,1074069568);(work,1073741824)])`;;

let ht_mt_return =
  MATCH_MP_TAC HT_MT_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`nt:int64`] THEN
  ASM_REWRITE_TAC[] THEN TRY (DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[]);;

let HT_BIN_MATCH = prove
 (ht_bin_match_spec,
  REWRITE_TAC[ensures;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_MT_CONTEXT THEN HT_BIN_HAVE HT_BIN_IDS THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`ctx:int64`;`work:int64`;`ht_mt_saved ctx work s`;
    `st:int32`;`mask:int64`;`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;
    `ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;`var:string->ht_plain_type->int32`;
    `table:int32->ht_plain_type`] HT_MT_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_MT_ROWS THEN MAP_EVERY EXISTS_TAC
       [`pc:num`;`stack:int64`;`limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_graph];
      REWRITE_TAC[ht_bin_live] THEN GEN_TAC THEN DISCH_TAC THEN
      DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:int32->ht_plain_tm) i`;`i:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "walk" o REWRITE_RULE[ht_mt_walk]) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_MATCH_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPECL [`ctx:int64`;`work:int64`] HT_MT_START_FRAME))) THEN
  HT_BIN_HAVE HT_MT_SAME THEN
  USE_THEN "walk" (MATCH_MP_TAC o SPECL [`j:int32`;`[]:(int32#int32)list`;`b:ht_match_book`;`u:x86state`]) THEN
  ASM_REWRITE_TAC[ht_mt_at;ht_mt_have;ht_mt_path;LENGTH;LE_0] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ht_mt_return;
    REWRITE_TAC[ht_mt_retry] THEN X_GEN_TAC `c:ht_match_book` THEN GEN_TAC THEN STRIP_TAC THEN ht_mt_return;
    REWRITE_TAC[ht_mt_ok] THEN X_GEN_TAC `c:ht_match_book` THEN X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (fun th -> MATCH_MP_TAC(SPECL [`st:int32`;`mask:int64`;`c:ht_match_book`;`v:x86state`]
      (MATCH_MP HT_MT_FINAL_POP th))) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ht_mt_return]);;
