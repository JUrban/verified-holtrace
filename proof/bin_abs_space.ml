(* The caller supplies three stack words. The slow path borrows four
   words below RSP and the DFS work area. No state in these is assumed. *)
needs "../../proof/bin_scratch.ml";;

let ht_abs_scratch = new_definition
 `ht_abs_scratch (stack:int64) (work:int64) =
     [(word_sub stack (word 32),32);(work,536870912)]`;;

let ht_abs_space = new_definition
 `ht_abs_space pc stack nodes nt work <=>
    ht_bin_tables nodes nt /\
    ALLPAIRS nonoverlapping [(word pc:int64,LENGTH ht_bin_abs_mc);(stack:int64,24)]
      [(nodes,2147483648);(nt,536870912)] /\
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_abs_mc);(stack,24);(nodes,2147483648);(nt,536870912)]
      (ht_abs_scratch stack work) /\
    nonoverlapping (word_sub stack (word 32),32) (work,536870912)`;;

let HT_ABS_WRITE_SPACE = prove
 (`!pc stack nodes nt work z.
    ht_abs_space pc stack nodes nt work /\ val(z:int32) < 134217728 ==>
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_abs_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]`,
  REWRITE_TAC[ht_abs_space;ht_bin_tables;ht_bin_slot;ht_bin_index;ADD_CLAUSES;
              fst HT_BIN_ABS_EXEC;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_ABS_SEEK_SPACE = prove
 (`!pc stack nodes nt work. ht_abs_space pc stack nodes nt work ==>
    nonoverlapping (word pc,LENGTH ht_bin_abs_mc) (word_sub stack (word 32),32) /\
    ht_seek_space (pc+319) (word_sub stack (word 32)) nodes work`,
  REWRITE_TAC[ht_abs_space;ht_abs_scratch;ht_seek_space;ALLPAIRS;ALL;
              fst HT_BIN_ABS_EXEC;fst HT_BIN_SEEK_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_ABS_SAVED = prove
 (`!pc stack nodes nt work y z s t.
    ht_abs_space pc stack nodes nt work /\ ht_seek_frame work s t /\
    ht_abs_saved pc stack nt y z s ==> ht_abs_saved pc stack nt y z t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. nonoverlapping (a,8) (work:int64,536870912))
    [word_sub stack (word 32);word_sub stack (word 24);
     word_sub stack (word 16);word_sub stack (word 8)]` MP_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_abs_space] o check (fun th -> fst(strip_comb(concl th)) = `ht_abs_space`)) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o
                 MATCH_MP HT_BIN_OUTSIDE o MATCH_MP HT_BIN_SEEK_KEEP) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_abs_saved]) THEN ASM_SIMP_TAC[ht_abs_saved]]);;

let HT_ABS_MEMORY = prove
 (`!pc stack nodes nt work s t es bits table limit leaf n p g.
    ht_abs_space pc stack nodes nt work /\
    ht_bin_preserve (ht_abs_scratch stack work) s t /\
    bytes_loaded s (word pc) ht_bin_abs_mc /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s)
    ==> bytes_loaded t (word pc) ht_bin_abs_mc /\
        ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt t) /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s /\
        read (memory :> bytes32 (word_add stack (word 8))) t =
          read (memory :> bytes32 (word_add stack (word 8))) s /\
        (!y. ht_bin_live 1 n p y ==>
           read (memory :> bytes64 (ht_bin_slot nodes y 8)) t =
           read (memory :> bytes64 (ht_bin_slot nodes y 8)) s)`,
  REWRITE_TAC[ht_abs_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE THEN MAP_EVERY EXISTS_TAC [`ht_abs_scratch stack work`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIN_GRAPH_FRAME THEN
    MAP_EVERY EXISTS_TAC [`ht_abs_scratch stack work`;`s:x86state`] THEN ASM_REWRITE_TAC[ALLPAIRS];
    FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
     [GSYM (CONJUNCT1 WORD_ADD_0)] THEN
    MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `24` THEN ASM_REWRITE_TAC[ARITH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `24` THEN
    ASM_REWRITE_TAC[ARITH];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ht_bin_slot] THEN MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `2147483648` THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `val(y:int32) < 134217728` MP_TAC THENL
     [ASM_MESON_TAC[ht_bin_graph;HT_BIN_LIVE];ARITH_TAC]]);;
