(* The capacity comparison applies only on a miss. *)
needs "../../proof/bin_collect_scan.ml";;

let ht_hc_change = new_definition
 `ht_hc_change work s t <=>
    ht_bin_preserve [(work,262144)] s t /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read RCX t = read RCX s /\ read RDX t = read RDX s`;;

let HT_HC_MISS = prove
 (`!pc work k. val k < 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144)
    ==> nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (ht_seek_stack work k,4)`,
  REWRITE_TAC[ht_seek_stack] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_HC_INSERT = prove
 (`!ys pc work (item:int32).
    LENGTH ys <= 65536 /\ nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+18) /\
          read RDI s = work /\ read RAX s = word(LENGTH ys) /\
          read R8 s = word_zx item /\ ht_seek_path work ys s)
     (\t. if LENGTH(ht_hc_add item ys) <= 65536 then
            read RIP t = word(pc+55) /\ read RAX t = word(LENGTH(ht_hc_add item ys)) /\
            ht_seek_path work (ht_hc_add item ys) t
          else read RIP t = word(pc+61))
     (ht_hc_change work)`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_HC_LENGTH THEN
  MP_TAC(SPEC_ALL HT_HC_FIND) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `MEM (item:int32) ys` THEN
  ASM_REWRITE_TAC[ht_hc_add] THEN ht_hc_quiet_keep THENL
   [HT_BIN_HAVE HT_HC_READ THEN ht_hc_stop THEN ASM_REWRITE_TAC[ht_hc_change] THEN
    MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_BIN_HAVE HT_HC_KEEP THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`word(LENGTH(ys:int32 list)):int64`] HT_HC_FULL) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN X_GEN_TAC `v:x86state` THEN
  ASM_CASES_TAC `LENGTH(ys:int32 list) < 65536` THEN ASM_REWRITE_TAC[] THEN ht_hc_scan_keep THEN
  (SUBGOAL_THEN `ht_bin_preserve [] s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC]) THENL
   [ALL_TAC;ht_hc_stop THEN ASM_REWRITE_TAC[LENGTH;LE_SUC_LT;ht_hc_change] THEN MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[] THEN NO_TAC] THEN
  SUBGOAL_THEN `val(word(LENGTH(ys:int32 list)):int64) < 65536` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`work:int64`;`word(LENGTH(ys:int32 list)):int64`;`item:int32`]
    HT_HC_APPEND) THEN ANTS_TAC THENL
   [MATCH_MP_TAC HT_HC_MISS THEN ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_HC_KEEP THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ht_br_keep
    (MATCH_MP (SPECL [`work:int64`;`word(LENGTH(ys:int32 list)):int64`;`v:x86state`;`t:x86state`]
       HT_HC_APPEND_FRAME) (ASSUME `val(word(LENGTH(ys:int32 list)):int64) < 65536`)) THEN
  ht_hc_stop THEN ASM_REWRITE_TAC[HT_SEEK_SUC;LENGTH;LE_SUC_LT;ht_hc_change] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_HC_PUSH THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_HC_READ THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]]);;
