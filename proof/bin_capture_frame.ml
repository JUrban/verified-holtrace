(* The only writable storage is the scratch reservation of the seek
   routine and the four stack words used to call it. *)
needs "../../proof/bin_capture_call.ml";;

let ht_cp_space = new_definition
 `ht_cp_space pc stack nodes ctx work <=>
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_capture_mc);(stack,8);(nodes,2147483648);(ctx,1074069568)]
      (ht_abs_scratch stack work) /\
    nonoverlapping (word_sub stack (word 32),32) (work,536870912)`;;

let HT_CP_SEEK_SPACE = prove
 (`!pc stack nodes ctx work. ht_cp_space pc stack nodes ctx work ==>
    nonoverlapping (word pc,LENGTH ht_bin_capture_mc) (word_sub stack (word 32),32) /\
    ht_seek_space (pc+145) (word_sub stack (word 32)) nodes work`,
  REWRITE_TAC[ht_cp_space;ht_abs_scratch;ht_seek_space;ALLPAIRS;ALL;
              fst HT_BIN_CAPTURE_EXEC;fst HT_BIN_SEEK_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_CP_SAVED = prove
 (`!pc stack nodes ctx work k m s t.
    ht_cp_space pc stack nodes ctx work /\ ht_seek_frame work s t /\
    ht_cp_saved pc stack ctx k m s ==> ht_cp_saved pc stack ctx k m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. nonoverlapping (a,8) (work:int64,536870912))
    [word_sub stack (word 32);word_sub stack (word 24);
     word_sub stack (word 16);word_sub stack (word 8)]` MP_TAC THENL
   [ht_mt_reg `ht_cp_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_cp_space]) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o
                 MATCH_MP HT_BIN_OUTSIDE o MATCH_MP HT_BIN_SEEK_KEEP) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_cp_saved]) THEN ASM_SIMP_TAC[ht_cp_saved]]);;

let HT_CP_STORE = prove
 (`!nodes bits live g var ws s t.
    ht_seek_store nodes bits live g var s /\ (!j. live j ==> val j < 134217728) /\
    ht_bin_preserve ws s t /\ ALL (nonoverlapping (nodes,2147483648)) ws
    ==> ht_seek_store nodes bits live g var t`,
  REWRITE_TAC[ht_seek_store] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  MP_TAC (SPECL [`nodes:int64`;`nodes:int64`;`ws:(int64#num)list`;`i:int32`] HT_BIN_ROW_SPACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALLPAIRS] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (nodes:int64) (word 0),536870912)) ws` MP_TAC THENL
     [MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `2147483648` THEN ASM_REWRITE_TAC[ARITH];
      SIMP_TAC[WORD_ADD_0]];
    REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  FIRST_ASSUM (fun th -> MP_TAC (check (is_exists o concl) (MATCH_MP th (ASSUME `(live:int32->bool) i`)))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_SIMP_TAC[ht_seek_row]);;

let HT_CP_MEMORY = prove
 (`!pc stack nodes ctx work s t bits live g var.
    ht_cp_space pc stack nodes ctx work /\
    ht_bin_preserve (ht_abs_scratch stack work) s t /\
    bytes_loaded s (word pc) ht_bin_capture_mc /\
    ht_seek_store nodes bits live g var s /\ (!j. live j ==> val j < 134217728)
    ==> bytes_loaded t (word pc) ht_bin_capture_mc /\
        ht_seek_store nodes bits live g var t /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_cp_space;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE;MATCH_MP_TAC HT_CP_STORE;ASM_SIMP_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`ht_abs_scratch stack work`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_cp_keep = new_definition
 `ht_cp_keep stack work s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read R9 t = read R9 s /\
    ht_bin_preserve (ht_abs_scratch stack work) s t`;;

let HT_CP_REGS = prove
 (`!stack work s t. ht_cp_regs s t ==> ht_cp_keep stack work s t`,
  REWRITE_TAC[ht_cp_regs;ht_cp_keep;ht_abs_scratch] THEN HT_BIN_PRESERVE_TAC);;

let HT_CP_START_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;R9;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\
        read RSI t = read RSI s /\ ht_bin_preserve [] s t`,
  HT_BIN_PRESERVE_TAC);;
