(* For a possible collision the binder must map to itself or be
   unassigned, and every other replacement must omit it. *)
needs "../../proof/bin_capture_inner.ml";;

let HT_CP_FIXED = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K ==>
    !i f k s goal.
    MEM i (ht_mb_passed b) /\ ht_bin_filter bits (g i) f /\
    K s /\ read RIP s = word(pc+57) /\ read R11 s = k /\ read R8 s = word_zx i /\ read RDX s = f /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+20) /\ read R11 t = k /\ ht_mb_safe g b i
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_cp_unpack THEN
  HT_BIN_HAVE HT_CP_PASSED THEN
  SUBGOAL_THEN `ht_mm_cell ctx st (ht_mb_map b) i s` MP_TAC THENL
   [ASM_SIMP_TAC[];REWRITE_TAC[ht_mm_cell] THEN STRIP_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`k:int64`;`i:int32`;`f:int64`;`st:int32`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 0)) s`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 4)) s`;ht_mt_bd] HT_CP_SELF) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THENL
   [ht_mt_finish;ALL_TAC] THEN
  SUBGOAL_THEN `ht_mb_map b i = word 0 \/ ht_mb_map b i = i` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ht_mt_apply HT_CP_INNERS [`ht_mb_bound b`;`i:int32`;`f:int64`;`k:int64`;
    `u:x86state`;`goal:x86state->bool`] THENL
   [SIMP_TAC[];ht_mt_reg `ht_cp_context` (fun th ->
      MP_TAC(el 5 (CONJUNCTS(REWRITE_RULE[ht_cp_context] th)))) THEN
    REWRITE_TAC[ht_mm_mem] THEN MESON_TAC[];
    ASM_REWRITE_TAC[ht_cp_count];
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ht_mb_safe] THEN ht_mt_done_tac]);;

let HT_CP_ONE = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K ==>
    !n i s goal.
    MEM i (ht_mb_passed b) /\ SUC n <= 65536 /\
    read (memory :> bytes32 (ht_mm_list ctx (word n) 64)) s = i /\
    K s /\ read RIP s = word(pc+20) /\ read R11 s = ht_cp_count (SUC n) /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+20) /\ read R11 t = ht_cp_count n /\ ht_mb_safe g b i
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_cp_unpack THEN
  HT_BIN_HAVE HT_CP_PASSED THEN
  ht_mt_reg `ht_seek_store` (fun th -> MP_TAC (MATCH_MP (REWRITE_RULE[ht_seek_store] th)
    (ASSUME `(live:int32->bool) i`))) THEN
  REWRITE_TAC[ht_seek_row] THEN DISCH_THEN(X_CHOOSE_THEN `h:int32`
    (X_CHOOSE_THEN `a:int32` (X_CHOOSE_THEN `f:int64` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CP_NEXT) THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`word n:int32`;`i:int32`;`f:int64`;
    `mask:int64`;`ht_mb_values b`] HT_CP_OUTER) THEN
  REWRITE_TAC[GSYM ht_cp_count] THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `word_and (f:int64) (word_or mask (ht_mb_values b)) = word 0` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THENL
   [HT_BIN_HAVE HT_MB_MISS_ONE THEN ht_mt_finish;
    ht_mt_apply HT_CP_FIXED [`i:int32`;`f:int64`;`ht_cp_count n`;`u:x86state`;`goal:x86state->bool`]]);;

let HT_CP_OUTERS = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K ==>
    !l s goal.
    (!i. MEM i l ==> MEM i (ht_mb_passed b)) /\ LENGTH l <= 65536 /\
    (!t. K t ==> ht_mm_array ctx 64 l t) /\
    K s /\ read RIP s = word(pc+20) /\ read R11 s = ht_cp_count (LENGTH l) /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. K t /\ read RIP t = word(pc+139) /\ (!i. MEM i l ==> ht_mb_safe g b i)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ht_mm_array;MEM;LENGTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_cp_count;WORD_ZX_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_CP_OUTER_END) THENL
     [ht_cp_unpack THEN ASM_REWRITE_TAC[];GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_STEP THEN ht_mt_finish];
    X_GEN_TAC `i:int32` THEN X_GEN_TAC `tail:int32 list` THEN DISCH_THEN(LABEL_TAC "tail") THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ht_mt_apply HT_CP_ONE [`LENGTH(tail:int32 list)`;`i:int32`;`s:x86state`;`goal:x86state->bool`] THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    USE_THEN "tail" (MATCH_MP_TAC o SPECL [`u:x86state`;`goal:x86state->bool`]) THEN
    ht_mt_done_tac THENL
     [ASM_MESON_TAC[];ASM_ARITH_TAC;ASM_MESON_TAC[];
      GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]]]);;
