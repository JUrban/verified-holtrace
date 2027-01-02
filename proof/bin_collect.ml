(* The result is exact, including the distinction between overflow
   and a union which fills the last slot. *)
needs "../../proof/bin_collect_call.ml";;

let ht_hc_result = new_definition
 `ht_hc_result work zs t <=>
    if LENGTH zs <= 65536 then
      read RAX t = word(LENGTH zs) /\ ~(read RAX t = word 0) /\ ht_seek_path work zs t
    else read RAX t = word 0`;;

let HT_HC_RETURN = prove
 (`!pc stack ra work zs.
    ~(zs = []) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ ht_hc_done pc work zs s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ ht_hc_result work zs t)
     (ht_bin_preserve [])`,
  REWRITE_TAC[ensures;ht_hc_done;ht_hc_result] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN ASM_CASES_TAC `LENGTH(zs:int32 list) <= 65536` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`T`;
     `word(LENGTH(zs:int32 list)):int64`] HT_HC_FINISH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN REWRITE_TAC[] THEN ht_br_keep HT_HC_FINISH_FRAME THEN
    HT_BIN_HAVE HT_HC_READ THEN HT_BIN_HAVE HT_HC_LENGTH THEN ht_hc_stop THEN ASM_REWRITE_TAC[];
    HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`F`;`read RAX s`]
      HT_HC_FINISH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN X_GEN_TAC `t:x86state` THEN
    REWRITE_TAC[] THEN ht_br_keep HT_HC_FINISH_FRAME THEN ht_hc_stop THEN ASM_REWRITE_TAC[]]);;

let HT_BIN_COLLECT = prove
 (`!pc stack ra work ys ptr xs (item:int32).
    ht_hc_distinct ys /\ LENGTH ys <= 65536 /\ LENGTH xs <= 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144) /\
    nonoverlapping (stack,8) (work,262144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [work;word(LENGTH ys);ptr;word(LENGTH xs);word_zx item] s /\
          ht_seek_path work ys s /\ ht_hc_input work ptr xs s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          ht_hc_result work (ht_hc_union ys (ht_hc_list item xs)) t)
     (ht_bin_preserve [(work,262144)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN MP_TAC(SPEC_ALL HT_HC_ENTER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN HT_BIN_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_HC_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_hc_frame work s v` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_hc_frame]) THENL
   [MATCH_MP_TAC HT_HC_FRAME_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`work:int64`;
    `ht_hc_union ys (ht_hc_list item xs)`] HT_HC_RETURN) THEN
  REWRITE_TAC[HT_HC_NONZERO] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BIN_OUTSIDE) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
    MAP_EVERY EXISTS_TAC [`[(work:int64,262144)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]);;
