(* Reach the shared writer with a certified inference, or go straight
   to rejection. The dispatch word and operand have no prerequisites. *)
needs "../../proof/bin_basic_assume.ml";;

let ht_br_done =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_br_ready] THEN TRY (MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN
    ASM_REWRITE_TAC[] THEN NO_TAC);;

let ht_br_in =
 [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`kt:int64`;`kind:int32`;`i:int32`;
  `n:int32`;`p:int32`;`z:int32`;`ar:int32`];;
let ht_br_one =
 [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`kt:int64`;`i:int32`;
  `val(n:int32)`;`val(p:int32)`;`z:int32`;`ar:int32`];;
let ht_br_body = `ht_dn_right nodes u (ht_dn_left nodes u i)`;;

let HT_BR_PREPARE = prove
 (`!pc stack nodes nt kt (kind:int32) (i:int32) n p z ar axs es db sets bits table limit leaf g.
    ht_br_space pc stack nodes nt kt /\ ht_bin_leaves leaf /\ ht_dc_eqleaf leaf /\
    table(word 0) = HBoolT ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          C_ARGUMENTS [nodes;nt;kt;word_join kind i;word_join (p:int32) (n:int32);word_join ar z] s /\
          ht_bin_graph es bits table limit leaf (val n) (val p) g (ht_bin_rows nodes nt s))
     (ht_br_ready pc stack kt z ar axs es db (ht_bin_live 1 (val n) (val p)) g sets)
     (ht_bin_preserve [(word_sub stack (word 8),8)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_CHAIN_TAC(SPEC_ALL HT_BR_ROUTE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "route")
     (STRIP_ASSUME_TAC o MATCH_MP HT_BR_ROUTE_KEEP)) THEN
  REMOVE_THEN "route" MP_TAC THEN COND_CASES_TAC THENL
   [STRIP_TAC;DISCH_TAC THEN ht_br_done] THEN
  HT_BIN_HAVE HT_BP_LIVE THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_basic_mc /\
    ht_bin_graph es bits table limit leaf (val(n:int32)) (val(p:int32)) g (ht_bin_rows nodes nt u)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC HT_BIN_CODE;MATCH_MP_TAC HT_BIN_GRAPH_FRAME] THEN
    MAP_EVERY EXISTS_TAC [ht_bi_nil;`s:x86state`] THEN ASM_REWRITE_TAC[ALL;ALLPAIRS];ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> if is_cond(concl th) then MP_TAC th else failwith "opcode") THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN STRIP_TAC THENL
   [ht_br_done THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:int32`;`i:int32`;`word 0:int32`;`[]:int32 list`] THEN
      ASM_REWRITE_TAC[WORD_ZX_0] THEN MATCH_MP_TAC HT_BR_REFLEXIVE THEN
      ASM_MESON_TAC[ht_bp_live;HT_BT_ROW];
      MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL (ht_br_one @ ht_br_theory) HT_BR_SINGLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ht_br_done] THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`nodes:int64`;`kt:int64`;`i:int32`;
    `word_join (ar:int32) (z:int32):int64`;`ht_dn_head nodes u i`;
    `ht_dn_head nodes u (ht_dn_left nodes u i)`;`ht_dn_right nodes u i`;ht_br_body] HT_BR_BETA) THENL
   [ASM_REWRITE_TAC[ht_dn_left;ht_dn_head;ht_dn_right];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN ht_br_keep HT_BR_BETA_KEEP THEN
  SUBGOAL_THEN `ht_bin_preserve [(word_sub stack (word 8),8)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC;
    MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_br_done THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:int32`;ht_br_body;`word 0:int32`;`[]:int32 list`] THEN
  ASM_REWRITE_TAC[WORD_ZX_0] THEN
  MATCH_MP_TAC HT_BR_REDEX THEN
  MAP_EVERY EXISTS_TAC [`bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;
    `limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`nt:int64`] THEN
  ASM_REWRITE_TAC[]);;
