(* The incoming list is read forwards, from immutable words. *)
needs "../../proof/bin_collect_insert.ml";;

let ht_hc_input = new_recursive_definition list_RECURSION
 `(ht_hc_input work ptr [] (s:x86state) <=> T) /\
  (ht_hc_input work ptr (CONS x xs) s <=>
     read (memory :> bytes32 ptr) s = x /\ nonoverlapping (ptr,4) (work,262144) /\
     ht_hc_input work (word_add ptr (word 4)) xs s)`;;

let ht_hc_state = new_definition
 `ht_hc_state pc work ys ptr xs s <=>
    bytes_loaded s (word pc) ht_bin_collect_mc /\ read RDI s = work /\
    read RAX s = word(LENGTH ys) /\ ht_seek_path work ys s /\
    read RDX s = ptr /\ read RCX s = word(LENGTH xs) /\ ht_hc_input work ptr xs s`;;

let ht_hc_frame = new_definition
 `ht_hc_frame work s t <=> ht_bin_preserve [(work,262144)] s t /\ read RSP t = read RSP s`;;

let HT_HC_FRAME_PRE = prove
 (`!work s t u. ht_bin_preserve [] s t /\ read RSP t = read RSP s /\ ht_hc_frame work t u
               ==> ht_hc_frame work s u`,
  REWRITE_TAC[ht_hc_frame] THEN MESON_TAC[HT_BIN_PRESERVE_PRE]);;

let HT_HC_FRAME_JOIN = prove
 (`!work s t u. ht_hc_frame work s t /\ ht_hc_frame work t u ==> ht_hc_frame work s u`,
  REWRITE_TAC[ht_hc_frame] THEN MESON_TAC[HT_BIN_PRESERVE_JOIN]);;

let HT_HC_INPUT_KEEP = prove
 (`!xs work ptr s t. ht_hc_input work ptr xs s /\ ht_bin_preserve [(work,262144)] s t
    ==> ht_hc_input work ptr xs t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_hc_input] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[]);;

let HT_HC_STATE_KEEP = prove
 (`!pc work ys ptr xs s t. ht_hc_state pc work ys ptr xs s /\ ht_hc_quiet s t
    ==> ht_hc_state pc work ys ptr xs t`,
  REWRITE_TAC[ht_hc_state;ht_hc_quiet] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_HC_KEEP THEN HT_BIN_HAVE HT_HC_READ THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_HC_INPUT_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[]);;

let HT_HC_STATE_CHANGE = prove
 (`!pc work ys ptr xs s t zs. ht_hc_state pc work ys ptr xs s /\ ht_hc_change work s t /\
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (work,262144) /\
    read RAX t = word(LENGTH zs) /\ ht_seek_path work zs t
    ==> ht_hc_state pc work zs ptr xs t`,
  REWRITE_TAC[ht_hc_state;ht_hc_change] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_HC_INPUT_KEEP THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
  MAP_EVERY EXISTS_TAC [`[(work:int64,262144)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]);;

let HT_HC_FETCH = prove
 (`!pc work ys ptr x xs.
    ensures x86
     (\s. read RIP s = word(pc+8) /\ ht_hc_state pc work ys ptr (CONS x xs) s)
     (\t. read RIP t = word(pc+18) /\ read R8 t = word_zx x /\
          ht_hc_state pc work ys (word_add ptr (word 4)) xs t)
     (ht_hc_frame work)`,
  REWRITE_TAC[ensures;ht_hc_state;ht_hc_input;HT_SEEK_SUC] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  HT_BIN_CHAIN_TAC(SPECL [`pc:num`;`ptr:int64`;`word(LENGTH(xs:int32 list)):int64`;`x:int32`]
    HT_HC_LOAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN ht_br_keep HT_HC_LOAD_FRAME THEN ht_hc_stop THEN
  HT_BIN_HAVE HT_HC_KEEP THEN HT_BIN_HAVE HT_HC_READ THEN
  SUBGOAL_THEN `ht_bin_preserve [(work,262144)] s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[];
    HT_BIN_HAVE HT_HC_INPUT_KEEP THEN ASM_REWRITE_TAC[ht_hc_frame]]);;
