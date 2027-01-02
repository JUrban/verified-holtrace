(* The only writable storage is the scratch reservation of the seek
   routine and the four stack words used to call it. *)
needs "../../proof/bin_exclude_call.ml";;

let ht_ex_space = new_definition
 `ht_ex_space pc stack nodes work <=>
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_exclude_mc);(stack,8);(nodes,2147483648)]
      (ht_abs_scratch stack work) /\
    nonoverlapping (word_sub stack (word 32),32) (work,536870912)`;;

let HT_EX_SEEK_SPACE = prove
 (`!pc stack nodes work. ht_ex_space pc stack nodes work ==>
    nonoverlapping (word pc,LENGTH ht_bin_exclude_mc) (word_sub stack (word 32),32) /\
    ht_seek_space (pc+78) (word_sub stack (word 32)) nodes work`,
  REWRITE_TAC[ht_ex_space;ht_abs_scratch;ht_seek_space;ALLPAIRS;ALL;
              fst HT_BIN_EXCLUDE_EXEC;fst HT_BIN_SEEK_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_EX_SAVED = prove
 (`!pc stack nodes work ctx k m s t.
    ht_ex_space pc stack nodes work /\ ht_seek_frame work s t /\
    ht_ex_saved pc stack ctx k m s ==> ht_ex_saved pc stack ctx k m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. nonoverlapping (a,8) (work:int64,536870912))
    [word_sub stack (word 32);word_sub stack (word 24);
     word_sub stack (word 16);word_sub stack (word 8)]` MP_TAC THENL
   [ht_mt_reg `ht_ex_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_space]) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o
                 MATCH_MP HT_BIN_OUTSIDE o MATCH_MP HT_BIN_SEEK_KEEP) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_ex_saved]) THEN ASM_SIMP_TAC[ht_ex_saved]]);;

let HT_EX_MEMORY = prove
 (`!pc stack nodes work s t bits live g var.
    ht_ex_space pc stack nodes work /\
    ht_bin_preserve (ht_abs_scratch stack work) s t /\
    bytes_loaded s (word pc) ht_bin_exclude_mc /\
    ht_seek_store nodes bits live g var s /\ (!j. live j ==> val j < 134217728)
    ==> bytes_loaded t (word pc) ht_bin_exclude_mc /\
        ht_seek_store nodes bits live g var t /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_ex_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE;MATCH_MP_TAC HT_CP_STORE;ASM_SIMP_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`ht_abs_scratch stack work`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_ex_keep = new_definition
 `ht_ex_keep stack work s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read R9 t = read R9 s /\
    ht_bin_preserve (ht_abs_scratch stack work) s t`;;

