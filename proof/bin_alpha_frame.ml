(* The search is independent of every byte initially in the shared
   scratch reservation. The incoming graph and return address survive. *)
needs "../../proof/bin_alpha_descend.ml";;

let ht_alpha_space = new_definition
 `ht_alpha_space pc stack nodes nt (work:int64) <=>
    ALL (\r. nonoverlapping r (work,2147483648))
        [(word pc,LENGTH ht_bin_alpha_mc);(stack,8);(nodes,2147483648);(nt,536870912)]`;;

let ht_alpha_saved = new_definition
 `ht_alpha_saved work s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read R8 t = read R8 s /\ ht_bin_preserve [(work,2147483648)] s t`;;

let HT_ALPHA_SAVED_JOIN = prove
 (`!work s t u. ht_alpha_saved work s t /\ ht_alpha_saved work t u
                 ==> ht_alpha_saved work s u`,
  REWRITE_TAC[ht_alpha_saved] THEN MESON_TAC[HT_BIN_PRESERVE_JOIN]);;

let HT_ALPHA_START_FRAME = prove
 (`!work s t. (MAYCHANGE [RIP;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
                ==> ht_alpha_saved work s t /\ read RDX t = read RDX s /\ read RCX t = read RCX s`,
  REWRITE_TAC[ht_alpha_saved] THEN HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_READ_FRAME = prove
 (`!work s t. ht_alpha_regs s t ==> ht_alpha_saved work s t`,
  REWRITE_TAC[ht_alpha_saved;ht_alpha_regs] THEN HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_EXIT_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
          ==> ht_bin_preserve [] s t`,
  HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_PUSH_FRAME = prove
 (`!work k. k < 134217728 ==> !s t.
    ht_alpha_push work (ht_alpha_pos k) s t ==> ht_alpha_saved work s t`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_alpha_push;ht_alpha_slot;ht_alpha_regs;ht_alpha_saved;HT_ALPHA_DEPTH;
               ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_CONTEXT = prove
 (`!pc stack nodes nt work s.
    ht_alpha_space pc stack nodes nt work /\
    bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RDI s = nodes /\
    read RSI s = nt /\ read R8 s = work
    ==> ht_alpha_context pc nodes nt work (ht_alpha_saved work s)`,
  REWRITE_TAC[ht_alpha_space;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_alpha_context] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_alpha_saved] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
    MAP_EVERY EXISTS_TAC [`[(work:int64,2147483648)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];
    MESON_TAC[HT_ALPHA_SAVED_JOIN;HT_ALPHA_READ_FRAME];
    MESON_TAC[HT_ALPHA_SAVED_JOIN;HT_ALPHA_PUSH_FRAME];
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ht_bin_index;ht_bin_slot;ht_alpha_slot;HT_ALPHA_DEPTH;ADD_CLAUSES;
                 ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC;GEN_TAC THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC]]);;

let HT_ALPHA_ROW_KEEP = prove
 (`!pc stack nodes nt work s t i u x tx fx.
    ht_alpha_space pc stack nodes nt work /\ ht_alpha_saved work s t /\
    val i < 134217728 /\ ht_bin_node nodes nt i u x tx fx s
    ==> ht_bin_node nodes nt i u x tx fx t`,
  REWRITE_TAC[ht_alpha_space;ALL;ht_alpha_saved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`[(work:int64,2147483648)]`;`i:int32`] HT_BIN_ROW_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_node]) THEN ASM_SIMP_TAC[ht_bin_node]);;

let HT_ALPHA_ROWS = prove
 (`!pc stack nodes nt work s es bits table limit leaf n p g var.
    ht_alpha_space pc stack nodes nt work /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_seek_ids (ht_bin_live 1 n p) g var
    ==> ht_alpha_rows nodes nt bits (ht_bin_live 1 n p) g var table (ht_alpha_saved work s)`,
  REWRITE_TAC[ht_bin_graph;ht_alpha_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN REWRITE_TAC[ht_bin_rows] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_ALPHA_ROW_KEEP THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`stack:int64`;`work:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_LIVE];
    ASM_MESON_TAC[ht_bin_term];
    ASM_MESON_TAC[HT_BIN_BINDER_TYPE];
    ASM_MESON_TAC[HT_BIN_SEARCH_FORM]]);;
