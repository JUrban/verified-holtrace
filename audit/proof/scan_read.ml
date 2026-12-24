(* Relate raw register outputs to the numeric parser. The call consumes
   digits only. Syntax and separator handling remain in ht_from_scan. *)
needs "../../proof/scan.ml";;
needs "../../proof/read.ml";;

let HT_REGISTER_MAGNITUDE = prove
 (`!xs s. LENGTH xs < 2 EXP 64 - 1 /\ ht_scan_result xs 0 s ==>
      ht_from_scan xs (val(read RAX s)) (val(read RDX s)) = ht_read_mag xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_scan_result] THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`xs:num list`;`0`] HT_SCAN) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH(SND(ht_scan xs 0)) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;HT_FROM_SCAN]];
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(SPECL [`xs:num list`;`val(read RAX s)`] HT_FAILED_SCAN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let HT_SCAN_MAGNITUDE = prove
 (`!bs a tbl pc stackpointer returnaddress. LENGTH bs < 2 EXP 64 - 1 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_scan_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl] s /\
           ht_input s a bs /\ ht_digits tbl s)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           (!m ys. ht_from_scan (MAP val bs) (val(read RAX s)) (val(read RDX s)) =
                   SOME(m,ys) <=> ht_magnitude (MAP val bs) m ys))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = returnaddress /\
         read RSP s = word_add stackpointer (word 8) /\
         ht_scan_result (MAP val (bs:byte list)) 0 s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HT_REGISTER_MAGNITUDE;LENGTH_MAP;HT_READ_MAG];
    MATCH_MP_TAC HT_SCAN_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
