(* The request contains both IDs. Only the low half is needed again
   on resumption. It is saved before calling the match dispatcher. *)
needs "../../proof/bin_instance_code.ml";;

let HT_BI_REQUEST = prove
 (`!pc stack nodes nt ctx ctl work base (i:int32) (j:int32).
    ~(i = word 0) /\
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 56),56) /\
    nonoverlapping (word_sub work (word 8),8) (word_sub stack (word 8),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word(pc+16) /\
          read RSP s = word_sub stack (word 48) /\ read RAX s = word_join i j /\
          ht_bi_saved stack nodes nt ctx ctl work s /\
          read (memory :> bytes64 (word_sub work (word 8))) s = base)
     (\s. read RIP s = word(pc+790) /\ read RSP s = word_sub stack (word 56) /\
          read (memory :> bytes64 (word_sub stack (word 56))) s = word(pc+61) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word_zx j /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;base] s)
     (MAYCHANGE [RIP;RSP;RCX;R8;R9;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 56))])`,
  REWRITE_TAC[ht_bi_saved] THEN ht_bi_start THEN EVERY(map ht_bi_step (1--5)) THEN
  EVERY(map ht_bi_load (6--10)) THEN ht_bi_step 11 THEN ht_bi_finish);;

let HT_BI_RESUME = prove
 (`!pc stack nodes nt ctx ctl work (j:int32).
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word(pc+61) /\
          read RSP s = word_sub stack (word 48) /\ read RAX s = word 1 /\
          ht_bi_saved stack nodes nt ctx ctl work s /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word_zx j)
     (\s. read RIP s = word(pc+11) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx (ht_seek_mark j);ctl;work] s)
     (MAYCHANGE [RIP;RCX;R8;R9;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_bi_saved;ht_seek_mark] THEN ht_bi_start THEN
  ht_bi_step 1 THEN ht_bi_step 2 THEN EVERY(map ht_bi_load (3--9)) THEN ht_bi_step 10 THEN
  ht_bi_finish);;

let HT_BI_START_KEEP = ht_bin_preserve_rule HT_BI_START `[(word_sub stack (word 48):int64,40)]`;;
let HT_BI_CALL_KEEP = ht_bin_preserve_rule HT_BI_CALL `[(word_sub stack (word 56):int64,8)]`;;
let HT_BI_REQUEST_KEEP = ht_bin_preserve_rule HT_BI_REQUEST
  `[(word_sub stack (word 8):int64,8);(word_sub stack (word 56),8)]`;;
let HT_BI_RESUME_KEEP = ht_bin_preserve_rule HT_BI_RESUME `[]:(int64#num)list`;;
let HT_BI_DONE_KEEP = ht_bin_preserve_rule HT_BI_DONE `[]:(int64#num)list`;;
let HT_BI_FAIL_KEEP = ht_bin_preserve_rule HT_BI_FAIL `[]:(int64#num)list`;;
