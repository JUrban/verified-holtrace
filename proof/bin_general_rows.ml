(* The row witnesses are chosen once in the incoming state. In
   particular they are independent of the current assignment. *)
needs "../../proof/bin_general_frame.ml";;

let HT_GG_ROW_KEEP = prove
 (`!nodes nt ws s t i u x tx fx.
    ALLPAIRS nonoverlapping [(nodes,2147483648);(nt,536870912)] ws /\ ht_bin_preserve ws s t /\
    val i < 134217728 /\ ht_bin_node nodes nt i u x tx fx s
    ==> ht_bin_node nodes nt i u x tx fx t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (INST [`i:int32`,`j:int32`] (SPEC_ALL HT_BIN_ROW_SPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_node]) THEN ASM_SIMP_TAC[ht_bin_node]);;

let HT_GG_ROWS = prove
 (`!pc stack nodes nt base ctx work e st es bits active table limit leaf n p g var.
    ht_gg_space pc stack nodes nt base ctx work /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt e) /\
    ht_bin_leaves leaf /\ ht_seek_ids (ht_bin_live 1 n p) g var
    ==> !b. ht_alpha_rows nodes nt bits (ht_bin_live 1 n p) g var table
      (ht_gg_run stack nodes nt base ctx work e st es bits active (ht_bin_live 1 n p) g b)`,
  REWRITE_TAC[ht_bin_graph;ht_alpha_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN REWRITE_TAC[ht_bin_rows] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ht_gg_run;ht_gg_kept] THEN STRIP_TAC THEN MATCH_MP_TAC HT_GG_ROW_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ht_gg_writes stack base ctx work`;`e:x86state`] THEN
    ht_mt_reg `ht_gg_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_gg_space;ALLPAIRS]) THEN
    ASM_REWRITE_TAC[ALLPAIRS] THEN ASM_MESON_TAC[HT_BIN_LIVE];
    ASM_MESON_TAC[ht_bin_term];
    ASM_MESON_TAC[HT_BIN_BINDER_TYPE];
    ASM_MESON_TAC[HT_BIN_SEARCH_FORM]]);;

let HT_GG_MEMORY = prove
 (`!pc stack nodes nt base ctx work e s es bits table limit leaf n p g.
    ht_gg_space pc stack nodes nt base ctx work /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) e s /\
    bytes_loaded e (word pc) ht_bin_general_mc /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt e) /\
    ht_lf_header base ctx work e
    ==> bytes_loaded s (word pc) ht_bin_general_mc /\
        ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
        ht_lf_header base ctx work s /\
        read (memory :> bytes64 stack) s = read (memory :> bytes64 stack) e`,
  REWRITE_TAC[ht_gg_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_sub base (word 16),8)) (ht_gg_writes stack base ctx work) /\
    ALL (nonoverlapping (word_sub base (word 8),8)) (ht_gg_writes stack base ctx work)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_gg_writes;ALL]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[ht_gg_writes;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ht_mt_reg `ht_lf_header` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_header]) THEN
  ASM_SIMP_TAC[ht_lf_header] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE;MATCH_MP_TAC HT_BIN_GRAPH_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`ht_gg_writes stack base ctx work`;`e:x86state`] THEN ASM_REWRITE_TAC[ALLPAIRS]);;

let HT_GG_SAVED = prove
 (`!pc stack nodes nt base ctx work used mask u v.
    ht_gg_space pc stack nodes nt base ctx work /\
    ht_gg_saved stack nodes nt base used mask u /\
    ht_bin_preserve (ht_lf_writes (word_sub stack (word 48)) ctx work) u v
    ==> ht_gg_saved stack nodes nt base used mask v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. ALL (nonoverlapping (a,8))
                      (ht_lf_writes (word_sub stack (word 48)) ctx work))
    [word_sub stack (word 8);word_sub stack (word 16);word_sub stack (word 24);
     word_sub stack (word 32);word_sub stack (word 40)]` MP_TAC THENL
   [ht_mt_reg `ht_gg_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_gg_space]) THEN
    REWRITE_TAC[ht_lf_writes;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_gg_saved]) THEN ASM_SIMP_TAC[ht_gg_saved]]);;

let HT_GG_LEND = prove
 (`!stack base ctx work e s t ws.
    ht_bin_preserve (ht_gg_writes stack base ctx work) e s /\ ht_bin_preserve ws s t /\
    (ws = [(word_sub stack (word 48),48)] \/
     ws = ht_lf_writes (word_sub stack (word 48)) ctx work)
    ==> ht_bin_preserve (ht_gg_writes stack base ctx work) e t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "area"))) THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_MORE THEN EXISTS_TAC `ws:(int64#num)list` THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "area" (DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ht_lf_writes;ht_gg_writes;ALL;FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;
