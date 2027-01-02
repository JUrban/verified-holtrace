(* The fast call's stack slot and the five saved registers can be
   reused by the general matcher as soon as the pair has been restored. *)
needs "../../proof/bin_walk_code.ml";;

let ht_bw_space = new_definition
 `ht_bw_space pc stack nodes nt base ctx work <=>
    ht_gg_space (pc+429) stack nodes nt base ctx work /\
    ALL (nonoverlapping (word pc,LENGTH ht_bin_walk_mc)) (ht_gg_writes stack base ctx work)`;;

let HT_BW_AREAS = prove
 (`!pc stack nodes nt base ctx work. ht_bw_space pc stack nodes nt base ctx work ==>
    nonoverlapping (word pc,LENGTH ht_bin_walk_mc) (word_sub stack (word 48),48) /\
    nonoverlapping (word_sub base (word 16),16) (word_sub stack (word 48),48) /\
    ht_mt_space (pc+50) (word_sub stack (word 48)) nodes nt ctx work /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 48),48)]`,
  REWRITE_TAC[ht_bw_space;ht_mt_space;ht_gg_space;ht_gg_writes;ALLPAIRS;ALL;
              fst HT_BIN_WALK_EXEC;fst HT_BIN_MATCH_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_BW_SAVE = prove
 (`!pc stack nodes nt base ctx work i j u v.
    ht_bw_space pc stack nodes nt base ctx work /\
    ht_gg_saved stack nodes nt i j base u /\
    ht_bin_preserve [(ctx,1074069568);(work,1073741824)] u v
    ==> ht_gg_saved stack nodes nt i j base v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. ALL (nonoverlapping (a,8))
                      [(ctx:int64,1074069568);(work:int64,1073741824)])
    [word_sub stack (word 8);word_sub stack (word 16);word_sub stack (word 24);
     word_sub stack (word 32);word_sub stack (word 40)]` MP_TAC THENL
   [ht_mt_reg `ht_bw_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bw_space;ht_gg_space]) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_gg_saved]) THEN ASM_SIMP_TAC[ht_gg_saved;ALL]]);;

let HT_BW_BORROW = prove
 (`!stack base ctx work s u v.
    ht_bin_preserve [(word_sub stack (word 48),48)] s u /\
    ht_bin_preserve [(ctx,1074069568);(work,1073741824)] u v
    ==> ht_bin_preserve (ht_gg_writes stack base ctx work) s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BIN_PRESERVE_APPEND THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_MORE THEN
  EXISTS_TAC `APPEND [(word_sub stack (word 48):int64,48)] [(ctx:int64,1074069568);(work:int64,1073741824)]` THEN
  ASM_REWRITE_TAC[ht_gg_writes;ALL;ALL_APPEND;FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  NONOVERLAPPING_TAC);;

let HT_BW_MEMORY = prove
 (`!pc stack nodes nt base ctx work s t es bits table limit leaf n p g.
    ht_bw_space pc stack nodes nt base ctx work /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) s t /\
    bytes_loaded s (word pc) ht_bin_walk_mc /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_lf_header base ctx work s
    ==> bytes_loaded t (word pc) ht_bin_walk_mc /\
        ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt t) /\
        ht_lf_header base ctx work t /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_bw_space] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE THEN MAP_EVERY EXISTS_TAC
      [`ht_gg_writes stack base ctx work`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    HT_BIN_HAVE HT_BW_PARTS THEN HT_BIN_HAVE HT_GG_MEMORY THEN ASM_REWRITE_TAC[]]);;

let HT_BW_EXTEND = prove
 (`!ctx st es bits active live g b c i j r t.
    ht_mb_extends b c /\ ht_lf_result ctx st es bits active live g c i j r t
    ==> ht_lf_result ctx st es bits active live g b i j r t`,
  REWRITE_TAC[ht_lf_result] THEN MESON_TAC[HT_MB_EXTENDS]);;
