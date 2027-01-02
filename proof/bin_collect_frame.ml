(* The only write fills a previously unused slot in the work array. *)
needs "../../proof/bin_collect_logic.ml";;

let ht_hc_quiet = new_definition
 `ht_hc_quiet s t <=>
    ht_bin_preserve [] s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RAX t = read RAX s /\ read R8 t = read R8 s /\ read RCX t = read RCX s /\
    read RDX t = read RDX s`;;

let HT_HC_SCAN_FRAME = prove
 (`!s t. ht_hc_scan_regs s t ==> ht_hc_quiet s t`,
  REWRITE_TAC[ht_hc_quiet;ht_hc_scan_regs] THEN HT_BIN_PRESERVE_TAC);;

let HT_HC_LOAD_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;R8;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_bin_preserve [] s t /\ read RSP t = read RSP s /\
        read RDI t = read RDI s /\ read RAX t = read RAX s`,
  HT_BIN_PRESERVE_TAC);;

let HT_HC_START_FRAME = ht_br_frame HT_HC_START;;
let HT_HC_FINISH_FRAME = ht_bin_preserve_rule HT_HC_FINISH ht_bi_nil;;

let HT_HC_APPEND_FRAME = prove
 (`!work k s t. val k < 65536 ==>
    (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes32 (ht_seek_stack work k)]) s t
    ==> ht_bin_preserve [(ht_seek_stack work k,4)] s t /\ ht_bin_preserve [(work,262144)] s t /\
        read RSP t = read RSP s /\ read RDI t = read RDI s /\
        read RCX t = read RCX s /\ read RDX t = read RDX s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_seek_stack] THEN HT_BIN_PRESERVE_TAC);;

let HT_HC_QUIET_JOIN = prove
 (`!s t u. ht_hc_quiet s t /\ ht_hc_quiet t u ==> ht_hc_quiet s u`,
  REWRITE_TAC[ht_hc_quiet] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_HC_QUIET_REFL = prove
 (`!s. ht_hc_quiet s s`, REWRITE_TAC[ht_hc_quiet;ht_bin_preserve]);;

let HT_HC_READ = prove
 (`!work ys s t. ht_seek_path work ys s /\ ht_bin_preserve [] s t ==> ht_seek_path work ys t`,
  MESON_TAC[HT_SEEK_PATH_EQ;HT_BIN_PRESERVE_NIL]);;

let HT_HC_KEEP = prove
 (`!pc s t. bytes_loaded s (word pc) ht_bin_collect_mc /\ ht_bin_preserve [] s t
            ==> bytes_loaded t (word pc) ht_bin_collect_mc`,
  MESON_TAC[HT_BIN_CODE;ALL]);;

let HT_HC_PROTECT = prove
 (`!work ys ws s t.
    ht_seek_path work ys s /\ ht_bin_preserve ws s t /\
    (!k. k < LENGTH ys ==> ALL (nonoverlapping (ht_seek_stack work (word k),4)) ws)
    ==> ht_seek_path work ys t`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_seek_path;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
    ASM_SIMP_TAC[LT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`s:x86state`] THEN
    ASM_SIMP_TAC[ARITH_RULE `k < n ==> k < SUC n`]]);;

let HT_HC_PUSH = prove
 (`!work ys x s t. LENGTH ys < 65536 /\ ht_seek_path work ys s /\
    ht_bin_preserve [(ht_seek_stack work (word(LENGTH ys)),4)] s t /\
    read (memory :> bytes32 (ht_seek_stack work (word(LENGTH ys)))) t = x
    ==> ht_seek_path work (CONS x ys) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_seek_path] THEN
  MATCH_MP_TAC HT_HC_PROTECT THEN MAP_EVERY EXISTS_TAC
   [`[(ht_seek_stack work (word(LENGTH(ys:int32 list))),4)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;ht_seek_stack] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word k:int64) = k /\ val(word(LENGTH(ys:int32 list)):int64) = LENGTH ys`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC]);;

let HT_HC_LENGTH = prove
 (`!xs:int32 list. LENGTH xs <= 65536 ==>
    val(word(LENGTH xs):int64) = LENGTH xs /\ (word(LENGTH xs):int64 = word 0 <=> xs = [])`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(xs:int32 list)):int64) = LENGTH xs` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;LENGTH_EQ_NIL]]);;
