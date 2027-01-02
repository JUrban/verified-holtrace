(* The walk never stores a pointer to its pair stack in the book. Only
   writes to the book can outlive a call. *)
needs "../../proof/bin_match_update.ml";;

let ht_mt_space = new_definition
 `ht_mt_space pc stack nodes nt ctx work <=>
    nonoverlapping (ctx,1074069568) (work,1073741824) /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_bin_match_mc);(stack,8);(nodes,2147483648);(nt,536870912)]
      [(ctx:int64,1074069568);(work:int64,1073741824)]`;;

let ht_mt_frame = new_definition
 `ht_mt_frame ws s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read RDX t = read RDX s /\ read R9 t = read R9 s /\ ht_bin_preserve ws s t`;;

let ht_mt_saved = new_definition
 `ht_mt_saved ctx work s t <=>
    ht_mt_frame [(ctx,1074069568);(work,1073741824)] s t`;;

let HT_MT_SAVED_JOIN = prove
 (`!ctx work s t u. ht_mt_saved ctx work s t /\ ht_mt_saved ctx work t u
                 ==> ht_mt_saved ctx work s u`,
  REWRITE_TAC[ht_mt_saved;ht_mt_frame] THEN MESON_TAC[HT_BIN_PRESERVE_JOIN]);;

let HT_MT_START_FRAME = prove
 (`!ctx work s t. (MAYCHANGE [RIP;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
                ==> ht_mt_saved ctx work s t /\ read RCX t = read RCX s /\ read R8 t = read R8 s /\
                    ht_bin_preserve [] s t`,
  REWRITE_TAC[ht_mt_saved;ht_mt_frame] THEN HT_BIN_PRESERVE_TAC);;

let HT_MT_READ_FRAME = prove
 (`!ctx work s t. ht_match_regs s t ==> ht_mt_saved ctx work s t /\ ht_bin_preserve [] s t`,
  REWRITE_TAC[ht_mt_saved;ht_mt_frame;ht_match_regs] THEN HT_BIN_PRESERVE_TAC);;

let HT_MT_EXIT_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
          ==> ht_bin_preserve [] s t`,
  HT_BIN_PRESERVE_TAC);;

let HT_MT_DEPTH = prove
 (`!n. n <= 134217728 ==>
    val(word n:int64) = n /\ ~(word_add (word n) (word 1):int64 = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_0] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n <= 134217728 ==> n + 1 < 2 EXP 64`] THEN ARITH_TAC]);;

let HT_MT_PUSH_FRAME = prove
 (`!ctx work k. k < 134217728 ==> !s t.
    ht_match_push work (word k) s t ==> ht_mt_saved ctx work s t /\
      ht_bin_preserve [(work,1073741824)] s t /\
      ht_bin_preserve [(ht_match_pair work (word k) 0,8)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_match_push;ht_match_pair;ht_match_regs;ht_mt_saved;ht_mt_frame;HT_MT_DEPTH;
               ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN HT_BIN_PRESERVE_TAC);;

let HT_MT_SET_FRAME = prove
 (`!ctx work i k. val i < 134217728 /\ k < 65536 ==> !s t.
    ht_mm_set_frame ctx i (word k) s t ==> ht_mt_saved ctx work s t /\
      ht_bin_preserve [(ctx,1074069568)] s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_mm_set_frame;ht_mm_list;ht_mm_slot;ht_match_regs;ht_mt_saved;ht_mt_frame;
               HT_MM_LENGTH;ARITH_RULE `k < 65536 ==> k <= 65536`] THEN HT_BIN_PRESERVE_TAC);;

let HT_MT_PASS_FRAME = prove
 (`!ctx work k. k < 16384 ==> !s t.
    ht_mm_pass_frame ctx (word k) s t ==> ht_mt_saved ctx work s t /\
      ht_bin_preserve [(ctx,1074069568)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_mm_pass_frame;ht_mm_list;ht_match_regs;ht_mt_saved;ht_mt_frame;
               HT_MM_LENGTH;ARITH_RULE `k < 16384 ==> k <= 65536`] THEN HT_BIN_PRESERVE_TAC);;

let ht_mt_context = new_definition
 `ht_mt_context pc nodes nt ctx work K <=>
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_match_mc /\
       read RDI s = nodes /\ read RSI s = nt /\ read RDX s = ctx /\ read R9 s = work) /\
    (!s t. K s /\ ht_mt_saved ctx work s t ==> K t) /\
    nonoverlapping (ctx,1074069568) (work,1073741824) /\
    nonoverlapping (word pc,LENGTH ht_bin_match_mc) (ctx,1074069568) /\
    (!j. val j < 134217728 ==> nonoverlapping (ht_bin_slot nodes j 8,8) (ctx,1074069568)) /\
    (!k j. k < 134217728 /\ val j < 134217728 ==>
       ALL (\a. nonoverlapping a (ht_match_pair work (word k) 0,8))
        [(word pc,LENGTH ht_bin_match_mc);(ht_bin_slot nodes j 4,4)])`;;

let HT_MT_CONTEXT = prove
 (`!pc stack nodes nt ctx work s.
    ht_mt_space pc stack nodes nt ctx work /\
    bytes_loaded s (word pc) ht_bin_match_mc /\ read RDI s = nodes /\
    read RSI s = nt /\ read RDX s = ctx /\ read R9 s = work
    ==> ht_mt_context pc nodes nt ctx work (ht_mt_saved ctx work s)`,
  REWRITE_TAC[ht_mt_space;ALLPAIRS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_mt_context;ALL] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_mt_saved;ht_mt_frame] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
    MAP_EVERY EXISTS_TAC [`[(ctx:int64,1074069568);(work:int64,1073741824)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL];
    MESON_TAC[HT_MT_SAVED_JOIN];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_bin_slot] THEN NONOVERLAPPING_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ht_bin_slot;ht_match_pair;HT_MT_DEPTH;ADD_CLAUSES;
                 ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN
    CONJ_TAC THEN NONOVERLAPPING_TAC]);;
