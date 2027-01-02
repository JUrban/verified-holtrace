(* The retry branch restores both original IDs even after the fast
   matcher has assigned a strict prefix of the pattern. *)
needs "../../proof/bin_walk_frame.ml";;

let ht_bw_answer = new_definition
 `ht_bw_answer stack ra base ctx work s st es bits active live g b i j t <=>
    (read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
     ht_lf_result ctx st es bits active live g b i j (read RAX t) t) /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) s t`;;

let HT_BW_RETURN = prove
 (`!pc stack ra nodes nt base ctx work s st es bits active live g b i j v.
    bytes_loaded v (word pc) ht_bin_walk_mc /\
    read RIP v = word(pc+16) /\ read RSP v = word_sub stack (word 40) /\
    read (memory :> bytes64 stack) v = ra /\
    ht_gg_saved stack nodes nt (word_zx i) (word_zx j) base v /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) s v /\
    ht_lf_result ctx st es bits active live g b i j (read RAX v) v
    ==> eventually x86 (ht_bw_answer stack ra base ctx work s st es bits active live g b i j) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`nt:int64`;
    `word_zx (i:int32):int64`;`word_zx (j:int32):int64`;`base:int64`;`read RAX v`] HT_BW_DIRECT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_lf_result];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BW_DIRECT_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  HT_BIN_HAVE HT_LF_RESULT THEN ASM_REWRITE_TAC[ht_bw_answer] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_BW_RETRY = prove
 (`!pc stack ra nodes nt base ctx work s st active b c i j v es bits table limit leaf n p g var.
    ht_bw_space pc stack nodes nt base ctx work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_bin_preserve (ht_gg_writes stack base ctx work) s v /\
    bytes_loaded v (word pc) ht_bin_walk_mc /\ read (memory :> bytes64 stack) v = ra /\
    read RIP v = word(pc+16) /\ read RSP v = word_sub stack (word 40) /\ read RAX v = word 2 /\
    ht_gg_saved stack nodes nt (word_zx i) (word_zx j) base v /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt v) /\
    ht_lf_header base ctx work v /\
    ht_mb_extends b c /\ ht_mb_valid es bits active (ht_bin_live 1 n p) g c /\
    ht_mm_mem ctx st active c v
    ==> eventually x86 (ht_bw_answer stack ra base ctx work s st es bits active
                           (ht_bin_live 1 n p) g b i j) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;
     `word_zx (i:int32):int64`;`word_zx (j:int32):int64`;`base:int64`;
     `ctx:int64`;`active:int64`] HT_BW_AGAIN) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_lf_header;ht_mm_mem];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BW_AGAIN_KEEP)) THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_gg_writes stack base ctx work) v w` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BIN_PRESERVE_ZERO];ALL_TAC] THEN
  HT_BIN_HAVE HT_BW_MEMORY THEN HT_BIN_HAVE HT_MT_SAME THEN
  MP_TAC (SPECL ([`pc+429`;`stack:int64`;`ra:int64`;`nodes:int64`;`nt:int64`;
    `i:int32`;`j:int32`;`base:int64`;`ctx:int64`;`work:int64`;`st:int32`;
    `active:int64`;`c:ht_match_book`] @ ht_lf_theory) HT_BIN_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_bw_space];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[HT_BW_PARTS];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_BW_EXTEND THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_bw_answer] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `w:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_bin_walk_spec =
 `!pc stack ra nodes nt ctx i j base work st active b es bits table limit leaf n p g var.
    ht_bw_space pc stack nodes nt base ctx work /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    ht_mb_valid es bits active (ht_bin_live 1 n p) g b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_walk_mc /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;base] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
          ht_lf_header base ctx work s /\ ht_mm_mem ctx st active b s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ht_lf_result ctx st es bits active (ht_bin_live 1 n p) g b i j (read RAX t) t)
     (ht_bin_preserve (ht_gg_writes stack base ctx work))`;;

let ht_bw_return =
  MATCH_MP_TAC HT_BW_RETURN THEN MAP_EVERY EXISTS_TAC [`pc:num`;`nodes:int64`;`nt:int64`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_lf_result];;

let HT_BIN_WALK = prove
 (ht_bin_walk_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_BW_AREAS THEN
  ONCE_REWRITE_TAC[GSYM ht_bw_answer] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`ctx:int64`;
    `word_zx (i:int32):int64`;`word_zx (j:int32):int64`;`base:int64`;`work:int64`] HT_BW_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_lf_header];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BW_CALL_KEEP)) THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_gg_writes stack base ctx work) s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BW_BORROW THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ht_bin_preserve];ALL_TAC] THEN
  HT_BIN_HAVE HT_BW_MEMORY THEN HT_BIN_HAVE HT_MM_MEM_KEEP THEN
  MP_TAC(SPECL ([`pc+50`;`word_sub stack (word 48):int64`;`word(pc+16):int64`;
    `nodes:int64`;`nt:int64`;`ctx:int64`;`i:int32`;`j:int32`;`work:int64`;
    `st:int32`;`active:int64`;`b:ht_match_book`] @ ht_lf_theory) HT_BIN_MATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[HT_BW_PARTS];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_lf_rsp] THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "matched"))) ASSUME_TAC) THEN
  HT_BIN_HAVE HT_BW_SAVE THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_gg_writes stack base ctx work) s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BW_BORROW THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_BIN_HAVE HT_BW_MEMORY THEN
  CONV_TAC (LAND_CONV ETA_CONV) THEN REMOVE_THEN "matched" STRIP_ASSUME_TAC THENL
   [ht_bw_return;
    MATCH_MP_TAC (SPEC_ALL HT_BW_RETRY) THEN ASM_REWRITE_TAC[];
    ht_bw_return THEN DISJ2_TAC THEN EXISTS_TAC `c:ht_match_book` THEN ASM_REWRITE_TAC[]]);;
