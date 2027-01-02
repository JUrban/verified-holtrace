(* Dispatch after a single insertion. Keep the remaining input live. *)
needs "../../proof/bin_collect_state.ml";;

let HT_HC_MORE = prove
 (`!pc work ys ptr (x:int32) xs.
    LENGTH ys <= 65536 /\ LENGTH xs <= 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144)
    ==> ensures x86
     (\s. read RIP s = word(pc+18) /\ read R8 s = word_zx x /\
          ht_hc_state pc work ys ptr xs s)
     (\t. if LENGTH(ht_hc_add x ys) <= 65536 then
            read RIP t = (if xs = [] then word(pc+60) else word(pc+8)) /\
            ht_hc_state pc work (ht_hc_add x ys) ptr xs t
          else read RIP t = word(pc+61))
     (ht_hc_frame work)`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ys:int32 list`;`pc:num`;`work:int64`;`x:int32`] HT_HC_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_hc_state] o
       check (fun th -> is_comb(concl th) && fst(strip_comb(concl th)) = `ht_hc_state`)) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `LENGTH(ht_hc_add x ys) <= 65536` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC;ht_hc_stop THEN ASM_REWRITE_TAC[ht_hc_frame] THEN
    ASM_MESON_TAC[ht_hc_change]] THEN
  HT_BIN_HAVE HT_HC_STATE_CHANGE THEN
  MP_TAC(SPEC `xs:int32 list` HT_HC_LENGTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`word(LENGTH(xs:int32 list)):int64`] HT_HC_NEXT) THENL
   [ASM_MESON_TAC[ht_hc_state];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ht_hc_scan_keep THEN ht_hc_stop THEN
  HT_BIN_HAVE HT_HC_STATE_KEEP THEN ASM_REWRITE_TAC[ht_hc_frame] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_hc_change] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_hc_change`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN
  EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
