(* The result always has a left ID. A zero high word represents the
   original formula. A nonzero high word is the right side. *)
needs "../../proof/bin_decompose_logic.ml";;

let HT_DC_SINGLE = prove
 (`!i:int32. word_zx i:int64 = word_join (word 0:int32) i`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let ht_dc_frame = new_definition
 `ht_dc_frame s t <=> ht_bin_preserve [] s t /\ read R9 t = read R9 s /\
                       read R10 t = read R10 s /\ read R11 t = read R11 s`;;

let HT_DC_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;RSI;RCX;RDX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
        ==> ht_dc_frame s t`, REWRITE_TAC[ht_dc_frame] THEN HT_BIN_PRESERVE_TAC);;

let HT_BIN_DECOMPOSE = prove
 (`!pc stack ra nodes nt i es bits table limit leaf n p g.
    ht_bin_live 1 n p i /\ ht_bin_leaves leaf /\ ht_dc_eqleaf leaf ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_decompose_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;word_zx i] s /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ?l r. read RAX t = word_join r l /\ ht_dc_form (ht_bin_live 1 n p) g i l r)
     ht_dc_frame`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`nodes:int64`;`i:int32`;
    `ht_dn_head nodes s i`;`ht_dn_head nodes s (ht_dn_left nodes s i)`;
    `ht_dn_head nodes s (ht_dn_left nodes s (ht_dn_left nodes s i))`;
    `ht_dn_right nodes s (ht_dn_left nodes s i)`;`ht_dn_right nodes s i`] HT_DC_RAW) THENL
   [ASM_REWRITE_TAC[ht_dn_left;ht_dn_head;ht_dn_right];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_DC_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [HT_BIN_HAVE HT_DC_SIDES THEN MAP_EVERY EXISTS_TAC
      [`ht_dn_right nodes s (ht_dn_left nodes s i)`;`ht_dn_right nodes s i`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`i:int32`;`word 0:int32`] THEN
    ASM_REWRITE_TAC[ht_dc_form;ht_bt_sentence;HT_DC_SINGLE]]);;
