(* The assumption handler uses a singleton hypothesis even if the
   conclusion is returned as a pair of equality sides. *)
needs "../../proof/bin_basic_frame.ml";;

let ht_br_ready = new_definition
 `ht_br_ready pc stack kt z ar axs es db live g sets t <=>
    read RSP t = stack /\
    (read RIP t = word(pc+124) \/
     read RIP t = word(pc+165) /\ read R10 t = kt /\ read R11 t = word_join (ar:int32) (z:int32) /\
     ?l r h ids. read RCX t = word_zx l /\ read R8 t = word_zx r /\ read R9 t = word_zx h /\
                 ht_pub_fact axs es db live g sets l r h ids)`;;

let ht_br_theory =
 [`axs:ht_plain_tm->bool`;`es:ht_plain_entry list`;`db:(ht_view_tm->bool)->ht_view_tm->bool`;
  `sets:int32->int32 list->bool`;`bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;
  `limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`g:int32->ht_plain_tm`];;

let ht_br_dec_args =
 [`pc+267`;`word_sub stack (word 8):int64`;`word(pc+156):int64`;
  `nodes:int64`;`nt:int64`;`i:int32`;`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;
  `table:int32->ht_plain_type`;`limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
  `n:num`;`p:num`;`g:int32->ht_plain_tm`];;

let HT_BR_SINGLE = prove
 (`!pc stack nodes nt kt i n p z ar axs es db sets bits table limit leaf g.
    ht_br_space pc stack nodes nt kt /\ ht_bin_live 1 n p i /\ ht_bin_leaves leaf /\
    ht_dc_eqleaf leaf /\ table(word 0) = HBoolT
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+132) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = nt /\ read RCX s = word_zx i /\
          read R10 s = kt /\ read R11 s = word_join ar z /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (ht_br_ready pc stack kt z ar axs es db (ht_bin_live 1 n p) g sets)
     (ht_bin_preserve [(word_sub stack (word 8),8)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_mt_reg `ht_br_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_br_space;ALLPAIRS]) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`kt:int64`;
    `i:int32`;`word_join (ar:int32) (z:int32):int64`;
    `read (memory :> bytes32 (ht_bin_index nt i)) s`] HT_BR_ASSUME) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THEN ht_br_keep HT_BR_ASSUME_KEEP THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_br_ready]] THEN
  HT_BIN_HAVE HT_BT_ROW THEN
  SUBGOAL_THEN `val (i:int32) < 134217728 /\ ht_pgood es ((g:int32->ht_plain_tm) i) HBoolT`
    STRIP_ASSUME_TAC THENL
   [ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
    ASM_MESON_TAC[HT_BIN_LIVE];ALL_TAC] THEN
  HT_BIN_HAVE HT_BR_RETURN THEN
  MP_TAC(SPECL ht_br_dec_args HT_BIN_DECOMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[HT_BR_PARTS] THEN MATCH_MP_TAC HT_BIN_GRAPH_FRAME THEN
    MAP_EVERY EXISTS_TAC [ht_br_stack;`s:x86state`] THEN ASM_REWRITE_TAC[ALLPAIRS];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_dc_frame;
    WORD_RULE `word_add (word_sub (x:int64) (word 8)) (word 8) = x`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`u:x86state`;`v:x86state`] HT_BR_UNCHANGED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`kt:int64`;`word_join (ar:int32) (z:int32):int64`;
    `l:int32`;`r:int32`;`word_zx (ht_seek_mark i):int64`] HT_BR_SIDES) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ht_br_keep HT_BR_SIDES_KEEP THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_br_ready] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`l:int32`;`r:int32`;`ht_seek_mark i`;`[i:int32]`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BR_ASSUMPTION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;
