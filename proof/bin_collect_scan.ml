(* Search exactly the initialized prefix, including the full-array case. *)
needs "../../proof/bin_collect_frame.ml";;

let ht_hc_quiet_keep =
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC (REWRITE_RULE[ht_hc_quiet] th)));;

let ht_hc_scan_keep =
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> let q = MATCH_MP HT_HC_SCAN_FRAME th in
              ASSUME_TAC q THEN STRIP_ASSUME_TAC (REWRITE_RULE[ht_hc_quiet] q)));;

let ht_hc_stop = MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES));;

let HT_HC_SEARCH = prove
 (`!ys pc work (item:int32).
    LENGTH ys <= 65536 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\
          read RIP s = (if ys = [] then word(pc+40) else word(pc+26)) /\
          read RDI s = work /\ read R9 s = word(LENGTH ys) /\
          read R8 s = word_zx item /\ ht_seek_path work ys s)
     (\t. read RIP t = (if MEM item ys then word(pc+55) else word(pc+40)))
     ht_hc_quiet`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ensures;MEM;LENGTH;LE_0] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[HT_HC_QUIET_REFL];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int32`;`ys:int32 list`] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[ensures;MEM;NOT_CONS_NIL;HT_SEEK_SUC;LENGTH;ht_seek_path] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ys:int32 list) <= 65536` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  HT_BIN_HAVE HT_HC_LENGTH THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`work:int64`;`word(LENGTH(ys:int32 list)):int64`;
    `x:int32`;`item:int32`] HT_HC_SCAN_ONE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `item:int32 = x` THEN ASM_REWRITE_TAC[] THEN
  ht_hc_scan_keep THENL [ht_hc_stop THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`work:int64`;`item:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [HT_BIN_HAVE HT_HC_KEEP THEN HT_BIN_HAVE HT_HC_READ THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_HC_QUIET_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_HC_FIND = prove
 (`!ys pc work (item:int32).
    LENGTH ys <= 65536 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+18) /\
          read RDI s = work /\ read RAX s = word(LENGTH ys) /\
          read R8 s = word_zx item /\ ht_seek_path work ys s)
     (\t. read RIP t = (if MEM item ys then word(pc+55) else word(pc+40)))
     ht_hc_quiet`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_HC_LENGTH THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`word(LENGTH(ys:int32 list)):int64`] HT_HC_VISIT) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN X_GEN_TAC `u:x86state` THEN ht_hc_scan_keep THEN
  MP_TAC(SPEC_ALL HT_HC_SEARCH) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [HT_BIN_HAVE HT_HC_KEEP THEN HT_BIN_HAVE HT_HC_READ THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_hc_stop THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_HC_QUIET_JOIN THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;
