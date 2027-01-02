(* The untrusted keep bit only suppresses an optimization. Both branches
   establish exactly the filter invariant needed for future exclusion. *)
needs "../../proof/bin_abs_node.ml";;

let HT_ABS_CHOOSE = prove
 (`!pc stack nodes nt x y z k fx fy work bits var es table limit leaf n p g name a.
    ht_abs_space pc stack nodes nt work /\ ht_bin_live 1 n p x /\
    ht_bin_live 1 n p y /\ g x = HVarM (ht_user name) a /\
    ht_bin_filter bits (g y) fy /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
          read RIP s = word(pc + (if ht_abs_short k fx fy then 273 else 225)) /\
          read RSP s = stack /\ read R10 s = fy /\
          C_ARGUMENTS [nodes;nt;fx;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\t. ?flags. ht_abs_out pc stack nodes nt x y z flags t /\
          ht_bin_filter bits (HAbsM (ht_user name) a (g y)) flags)
     (ht_bin_preserve (ht_abs_scratch stack work))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    REWRITE_TAC[ht_bin_preserve] THEN EXISTS_TAC `fy:int64` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[C_ARGUMENTS]) THEN ASM_SIMP_TAC[ht_abs_out;HT_BIN_KEEP];
    MP_TAC (SPEC_ALL HT_ABS_FILTER) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]]);;

let ht_abs_writes = new_definition
 `ht_abs_writes stack work nodes nt z =
    APPEND (ht_abs_scratch stack work) [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]`;;

let ht_abs_insert_spec =
 `!pc stack ra nodes nt x y z k fx fy work bits var es table limit leaf n p g name a tx ty n' p'.
    ht_abs_space pc stack nodes nt work /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    g x = HVarM (ht_user name) a /\
    ht_bin_term es bits table (g x) tx fx /\ ht_bin_term es bits table (g y) ty fy /\
    ht_bin_type_row table (ht_abs_index k) (word 4) tx ty /\ val(ht_abs_index k) < limit /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
          read RIP s = word(pc + (if ht_abs_short k fx fy then 273 else 225)) /\
          read RSP s = stack /\ read R10 s = fy /\
          C_ARGUMENTS [nodes;nt;fx;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes32 (word_add stack (word 8))) s = k /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = word 1 /\
          ht_bin_graph es bits table limit leaf n' p'
            (ht_bin_add g z (HAbsM (ht_user name) a (g y))) (ht_bin_rows nodes nt t))
     (ht_bin_preserve (ht_abs_writes stack work nodes nt z))`;;

let HT_ABS_INSERT = prove
 (ht_abs_insert_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_ABS_CHOOSE) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_MESON_TAC[ht_bin_term;ht_bin_child];
    DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `flags:int64` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  HT_BIN_HAVE HT_ABS_MEMORY THEN
  SUBGOAL_THEN `val(z:int32) < 134217728` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN ASM_MESON_TAC[HT_BIN_LIVE];
    ALL_TAC] THEN HT_BIN_HAVE HT_ABS_WRITE_SPACE THEN
  MP_TAC (SPEC_ALL HT_BIN_ABS_WRITE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BIN_WRITE_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_abs_writes] THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_abs_space] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_abs_space`)) THEN
    HT_BIN_HAVE HT_ABS_BUILD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIN_PRESERVE_APPEND THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;
