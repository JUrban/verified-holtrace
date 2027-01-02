(* The assignment list is read backwards, but every entry queries
   the final value rather than the value at the time it was appended. *)
needs "../../proof/bin_capture_context.ml";;

let HT_CP_OTHER = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K ==>
    !i f k m j s goal.
    MEM i (ht_mb_passed b) /\ ht_bin_filter bits (g i) f /\ MEM j (ht_mb_bound b) /\
    K s /\ read RIP s = word(pc+84) /\ read R11 s = k /\
    read R8 s = word_zx i /\ read RDX s = f /\ read R10 s = ht_cp_count (SUC m) /\
    SUC m <= 65536 /\ read (memory :> bytes32 (ht_mm_list ctx (word m) 65600)) s = j /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+84) /\ read R11 t = k /\ read R8 t = word_zx i /\
         read RDX t = f /\ read R10 t = ht_cp_count m /\ ht_mb_other g b i j ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_cp_unpack THEN
  HT_BIN_HAVE HT_CP_BOUND THEN HT_BIN_HAVE HT_CP_PASSED THEN
  SUBGOAL_THEN `~(i:int32 = word 0) /\ ht_mm_cell ctx st (ht_mb_map b) j s` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  ht_mt_reg `ht_mm_cell` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_cell]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CP_NEXT) THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`k:int64`;`word m:int32`;`i:int32`;`j:int32`;
    `f:int64`;`ht_mb_map b j`] HT_CP_INNER) THEN
  REWRITE_TAC[GSYM ht_cp_count] THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `(j:int32) = i` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THEN
    SUBGOAL_THEN `ht_mb_other g b i j` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[ht_mb_other];ht_mt_finish];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THEN
  MP_TAC (SPECL (ht_cp_args @ [`k:int64`;`ht_cp_count m`;`i:int32`;`f:int64`;
    `ht_mb_map b j`] @ ht_cp_graph) HT_CP_SEARCH) THEN
  ANTS_TAC THENL [ht_mt_done_tac;DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(K:x86state->bool) u`))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(K:x86state->bool) t` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `u:x86state` THEN ht_mt_done_tac;ALL_TAC]) THENL
   [ht_mt_finish;HT_BIN_HAVE HT_CP_CLEAR THEN ht_mt_finish]);;

let HT_CP_INNERS = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K ==>
    !l i f k s goal.
    MEM i (ht_mb_passed b) /\ ht_bin_filter bits (g i) f /\
    (!j. MEM j l ==> MEM j (ht_mb_bound b)) /\ LENGTH l <= 65536 /\
    (!t. K t ==> ht_mm_array ctx 65600 l t) /\
    K s /\ read RIP s = word(pc+84) /\ read R11 s = k /\
    read R8 s = word_zx i /\ read RDX s = f /\ read R10 s = ht_cp_count (LENGTH l) /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+20) /\ read R11 t = k /\
         (!j. MEM j l ==> ht_mb_other g b i j) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ht_mm_array;MEM;LENGTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_cp_count;WORD_ZX_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`k:int64`] HT_CP_INNER_END) THENL
     [ht_cp_unpack THEN ASM_REWRITE_TAC[];GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THEN ht_mt_finish];
    X_GEN_TAC `j:int32` THEN X_GEN_TAC `tail:int32 list` THEN DISCH_THEN(LABEL_TAC "tail") THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ht_mt_apply HT_CP_OTHER [`i:int32`;`f:int64`;`k:int64`;`LENGTH(tail:int32 list)`;
      `j:int32`;`s:x86state`;`goal:x86state->bool`] THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    USE_THEN "tail" (MATCH_MP_TAC o SPECL
     [`i:int32`;`f:int64`;`k:int64`;`u:x86state`;`goal:x86state->bool`]) THEN
    ht_mt_done_tac THENL
     [ASM_MESON_TAC[];ASM_ARITH_TAC;ASM_MESON_TAC[];
      GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]]]);;
