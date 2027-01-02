(* The outer path is disjoint from the temporary work of the nested
   calls. The deepest stack use is 48 + 48 + 32 bytes. *)
needs "../../proof/bin_general_call.ml";;

let ht_gg_writes = new_definition
 `ht_gg_writes (stack:int64) (base:int64) (ctx:int64) (work:int64) =
     [(base,2147483648);(word_sub stack (word 128),128);(ctx,1074069568);(work,2147483648)]`;;

let ht_gg_space = new_definition
 `ht_gg_space pc stack nodes nt base ctx work <=>
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_general_mc);(stack,8);(nodes,2147483648);(nt,536870912);
       (word_sub base (word 16),16)]
      (ht_gg_writes stack base ctx work) /\
    nonoverlapping (ctx,1074069568) (work,2147483648) /\
    nonoverlapping (word_sub stack (word 128),128) (work,2147483648) /\
    nonoverlapping (word_sub stack (word 128),128) (ctx,1074069568) /\
    nonoverlapping (base,2147483648) (ctx,1074069568) /\
    nonoverlapping (base,2147483648) (work,2147483648) /\
    nonoverlapping (base,2147483648) (word_sub stack (word 128),128)`;;

let ht_gg_kept = new_definition
 `ht_gg_kept stack nodes nt base ctx work e t <=>
    read RSP t = stack /\ read RDI t = nodes /\ read RSI t = nt /\ read R8 t = base /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) e t`;;

let ht_gg_run = new_definition
 `ht_gg_run stack nodes nt base ctx work e st es bits active live g b t <=>
    ht_gg_kept stack nodes nt base ctx work e t /\
    ht_mm_mem ctx st active b t /\ ht_mb_valid es bits active live g b`;;

let HT_GG_AREAS = prove
 (`!pc stack nodes nt base ctx work. ht_gg_space pc stack nodes nt base ctx work ==>
    nonoverlapping (word pc,LENGTH ht_bin_general_mc) (word_sub stack (word 48),48) /\
    ht_lf_space (pc+336) (word_sub stack (word 48)) nodes nt base ctx work /\
    ALL (nonoverlapping (base,2147483648)) [(word_sub stack (word 48),48)] /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 48),48)] /\
    ALL (nonoverlapping (base,2147483648)) (ht_lf_writes (word_sub stack (word 48)) ctx work) /\
    ALL (nonoverlapping (word_sub stack (word 40),40))
        (ht_lf_writes (word_sub stack (word 48)) ctx work)`,
  REWRITE_TAC[ht_gg_space;ht_gg_writes;ht_lf_space;ht_lf_writes;ALLPAIRS;ALL;
              fst HT_BIN_GENERAL_EXEC;fst HT_BIN_LEAF_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_GG_PUSH_FRAME = prove
 (`!stack nodes nt base ctx work e st es bits active live g b s t.
    nonoverlapping (base,2147483648) (ctx,1074069568) /\
    ht_gg_run stack nodes nt base ctx work e st es bits active live g b s /\
    ht_alpha_saved base s t
    ==> ht_gg_run stack nodes nt base ctx work e st es bits active live g b t`,
  REWRITE_TAC[ht_gg_run;ht_gg_kept;ht_alpha_saved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_MORE THEN EXISTS_TAC `[(base:int64,2147483648)]` THEN
    ASM_SIMP_TAC[ht_gg_writes;ALL];
    MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC [`[(base:int64,2147483648)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC]);;

let HT_GG_CONTEXT = prove
 (`!pc stack nodes nt base ctx work e st es bits active live g.
    ht_gg_space pc stack nodes nt base ctx work /\ bytes_loaded e (word pc) ht_bin_general_mc
    ==> !b. ht_gg_context pc nodes nt base
      (ht_gg_run stack nodes nt base ctx work e st es bits active live g b)`,
  REWRITE_TAC[ht_gg_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[ht_gg_context] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_gg_run;ht_gg_kept] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
    MAP_EVERY EXISTS_TAC [`ht_gg_writes stack base ctx work`;`e:x86state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HT_GG_PUSH_FRAME;HT_ALPHA_READ_FRAME];
    ASM_MESON_TAC[HT_GG_PUSH_FRAME;HT_ALPHA_PUSH_FRAME];
    GEN_TAC THEN DISCH_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_gg_writes;ALL]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[ht_bin_index;ht_bin_slot;ht_alpha_slot;HT_ALPHA_DEPTH;ADD_CLAUSES;
                 ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC;GEN_TAC THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC]]);;
