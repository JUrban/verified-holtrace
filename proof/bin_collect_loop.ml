(* The union fits exactly when the scan takes the successful exit.
   A failed call can leave a partly populated work list behind. *)
needs "../../proof/bin_collect_more.ml";;

let ht_hc_done = new_definition
 `ht_hc_done pc work ys t <=>
    if LENGTH ys <= 65536 then
      read RIP t = word(pc+60) /\ read RAX t = word(LENGTH ys) /\ ht_seek_path work ys t
    else read RIP t = word(pc+61)`;;

let HT_HC_OVERFLOW = prove
 (`!ys x xs. ht_hc_distinct ys /\ ~(LENGTH(ht_hc_add x ys) <= 65536)
    ==> ~(LENGTH(ht_hc_union (ht_hc_add x ys) xs) <= 65536)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`ht_hc_add x ys`;`xs:int32 list`]
    HT_HC_MONO) THEN ASM_SIMP_TAC[HT_HC_ADD] THEN ASM_ARITH_TAC);;

let ht_hc_advance xs =
  MP_TAC(SPECL [`pc:num`;`work:int64`;`ys:int32 list`;`ptr:int64`;`x:int32`;xs] HT_HC_MORE) THEN
  ASM_REWRITE_TAC[LENGTH;LE_0] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `LENGTH(ht_hc_add x ys) <= 65536` THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC;;

let HT_HC_LOOP = prove
 (`!xs pc work ys ptr (x:int32).
    ht_hc_distinct ys /\ LENGTH ys <= 65536 /\ LENGTH xs <= 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144)
    ==> ensures x86
     (\s. read RIP s = word(pc+18) /\ read R8 s = word_zx x /\
          ht_hc_state pc work ys ptr xs s)
     (\t. ht_hc_done pc work (ht_hc_union (ht_hc_add x ys) xs) t)
     (ht_hc_frame work)`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ensures;ht_hc_union;LENGTH;LE_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_hc_advance `[]:int32 list` THEN
    ht_hc_stop THEN ASM_REWRITE_TAC[ht_hc_done] THEN ASM_MESON_TAC[ht_hc_state];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:int32`;`xs:int32 list`] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[ensures;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_hc_advance `CONS (y:int32) xs` THENL
   [ALL_TAC;ht_hc_stop THEN
    MP_TAC(SPECL [`ys:int32 list`;`x:int32`;`CONS (y:int32) xs`] HT_HC_OVERFLOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_hc_done]] THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`work:int64`;`ht_hc_add x ys`;`ptr:int64`;
    `y:int32`;`xs:int32 list`] HT_HC_FETCH) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`work:int64`;`ht_hc_add x ys`;
    `word_add ptr (word 4):int64`;`y:int32`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_HC_ADD] THEN ASM_ARITH_TAC;DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[ht_hc_union] THEN
  MATCH_MP_TAC HT_HC_FRAME_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_HC_FRAME_JOIN THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]);;
