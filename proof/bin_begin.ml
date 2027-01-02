(* The only information needed between lemmas is an upper bound on
   every slot stamp. An all-zero stamp array satisfies it initially.
   Values and used lengths are irrelevant across this boundary. *)
needs "../../proof/bin_begin_code.ml";;

let ht_mm_epoch = new_definition
 `ht_mm_epoch ctx (st:int32) s <=>
    read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
    !i. val i < 134217728 ==>
        val (read (memory :> bytes32 (ht_mm_slot ctx i 0)) s) <= val st`;;

let HT_MM_EPOCH = prove
 (`!ctx st mask b s. ht_mm_mem ctx st mask b s ==> ht_mm_epoch ctx st s`,
  REWRITE_TAC[ht_mm_mem;ht_mm_epoch;ht_mm_cell] THEN MESON_TAC[]);;

let HT_MM_LATER = prove
 (`!st:int32. ~(word_add st (word 1) = word 0) ==> val st < val(word_add st (word 1))`,
  GEN_TAC THEN MP_TAC(ISPEC `st:int32` VAL_BOUND) THEN
  REWRITE_TAC[GSYM VAL_EQ_0;VAL_WORD_ADD_CASES;VAL_WORD_1;DIMINDEX_32] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HT_MM_BLANK = prove
 (`!ctx st s t.
    ht_mm_epoch ctx st s /\ ht_bin_preserve [(ctx,36)] s t /\ ~(word_add st (word 1) = word 0)
    ==> !i. val i < 134217728 ==>
        ht_mm_cell ctx (word_add st (word 1)) (ht_mb_map ht_mb_empty) i t`,
  REWRITE_TAC[ht_mm_epoch;ht_mb_empty;ht_mb_map;ht_mm_cell] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ht_mm_slot ctx i 0,4)) [(ctx,36)]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL;ht_mm_slot] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[GSYM VAL_EQ] THEN
  HT_BIN_HAVE HT_MM_LATER THEN
  MATCH_MP_TAC (ARITH_RULE `!a b. (?c. a <= c /\ c < b) ==> a <= b /\ ~(a = b)`) THEN
  EXISTS_TAC `val (st:int32)` THEN ASM_SIMP_TAC[]);;

let HT_BIN_BEGIN = prove
 (`!pc stack ra ctx mask st.
    nonoverlapping (word pc,LENGTH ht_bin_begin_mc) (ctx,36) /\
    nonoverlapping (stack,8) (ctx,36)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_begin_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [ctx;mask] s /\ ht_mm_epoch ctx st s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = word_zx (word_add st (word 1)) /\
          (~(word_add st (word 1) = word 0) ==>
           ht_mm_mem ctx (word_add st (word 1)) mask ht_mb_empty t))
     (ht_bin_preserve [(ctx,36)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_BEGIN_RAW) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_mm_epoch];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BEGIN_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MP_TAC(SPEC_ALL HT_MM_BLANK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ht_mb_empty] THEN DISCH_TAC] THEN
  ASM_SIMP_TAC[ht_mm_mem;ht_mb_empty;ht_mb_bound;ht_mb_passed;ht_mb_values;ht_mb_binders;
               LENGTH;ht_mm_array;ARITH]);;
