(* A zero input count selects the register operand. *)
needs "../../proof/bin_collect_loop.ml";;

let ht_hc_list = new_definition
 `ht_hc_list (item:int32) xs = if xs = [] then [item] else xs`;;

let HT_HC_ENTER = prove
 (`!xs pc work ys ptr (item:int32).
    LENGTH xs <= 65536 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word pc /\
          C_ARGUMENTS [work;word(LENGTH ys);ptr;word(LENGTH xs);word_zx item] s /\
          ht_seek_path work ys s /\ ht_hc_input work ptr xs s)
     (\t. read RIP t = (if xs = [] then word(pc+18) else word(pc+8)) /\
          read R8 t = word_zx item /\ ht_hc_state pc work ys ptr xs t)
     (ht_hc_frame work)`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_HC_LENGTH THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`work:int64`;`word(LENGTH(ys:int32 list)):int64`;
    `ptr:int64`;`word(LENGTH(xs:int32 list)):int64`;`word_zx (item:int32):int64`] HT_HC_START) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ht_br_keep HT_HC_START_FRAME THEN ht_hc_stop THEN
  HT_BIN_HAVE HT_HC_KEEP THEN HT_BIN_HAVE HT_HC_READ THEN
  SUBGOAL_THEN `ht_bin_preserve [(work,262144)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[];
    HT_BIN_HAVE HT_HC_INPUT_KEEP THEN ASM_REWRITE_TAC[ht_hc_state;ht_hc_frame]]);;

let HT_HC_RUN = prove
 (`!xs pc work ys ptr (item:int32).
    ht_hc_distinct ys /\ LENGTH ys <= 65536 /\ LENGTH xs <= 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144)
    ==> ensures x86
     (\s. read RIP s = (if xs = [] then word(pc+18) else word(pc+8)) /\
          read R8 s = word_zx item /\ ht_hc_state pc work ys ptr xs s)
     (\t. ht_hc_done pc work (ht_hc_union ys (ht_hc_list item xs)) t)
     (ht_hc_frame work)`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_hc_list;ht_hc_union] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`[]:int32 list`;`pc:num`;`work:int64`;`ys:int32 list`;`ptr:int64`;`item:int32`]
     HT_HC_LOOP) THEN ASM_REWRITE_TAC[ht_hc_union];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int32`;`xs:int32 list`] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ensures;ht_hc_list;NOT_CONS_NIL;ht_hc_union;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPEC_ALL HT_HC_FETCH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xs:int32 list`;`pc:num`;`work:int64`;`ys:int32 list`;
    `word_add ptr (word 4):int64`;`x:int32`] HT_HC_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_HC_FRAME_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_HC_NONZERO = prove
 (`!ys item xs. ~(ht_hc_union ys (ht_hc_list item xs) = [])`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC o AP_TERM `set_of_list:int32 list->int32->bool`) THEN
  REWRITE_TAC[HT_HC_UNION;set_of_list;ht_hc_list] THEN
  STRUCT_CASES_TAC (ISPEC `xs:int32 list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL;set_of_list] THEN SET_TAC[]);;
