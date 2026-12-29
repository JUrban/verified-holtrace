(* The outer loop checks type tags and scans the remaining tail for
   duplicates. The count is only a measure in the logic. *)
needs "../outer-proof/unique.ml";;

let ht_flat_slot = new_definition
 `ht_flat_slot slots p m =
   read (bytes64 (word_add slots (word(8 * val(read (bytes64 p) m))))) m`;;

let ht_flat_type = new_definition
 `ht_flat_type tb slots p m =
    read (bytes64 (ht_key_addr tb (word_zx (word_zx (ht_flat_slot slots p m):int32)))) m`;;

let ht_bool_run = new_recursive_definition num_RECURSION
 `(ht_bool_run 0 tb slots m p <=> T) /\
  (ht_bool_run (SUC n) tb slots m p <=>
    ht_flat_type tb slots p m = word 0 /\
    ht_bool_run n tb slots m (word_add p (word 8)))`;;

let HT_WEAVE_HIGH = prove
 (`!m (p:int64). read (bytes32 (word_add p (word 4))) m =
    word_zx (word_ushr (read (bytes64 p) m) 32)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`entirety:(int64->byte,int64->byte)component`;`p:int64`;`m:int64->byte`]
    (el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
  REWRITE_TAC[COMPOSE_ENTIRETY] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_BLAST);;

let HT_WEAVE_ID = prove
 (`!slots cache p m. ht_weave_key slots cache p m =
     read (bytes32 (word_add cache (word(4 * val(word_ushr (ht_flat_slot slots p m) 32))))) m`,
  REWRITE_TAC[ht_flat_slot;ht_weave_key;WORD_RULE
    `word_add s (word(k+4)):int64 = word_add (word_add s (word k)) (word 4)`;
    HT_WEAVE_HIGH] THEN
  let val_high = prove
   (`!w:int64. val (word_zx (word_ushr w 32):int32) = val (word_ushr w 32)`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM HT_WEAVE_ZX] THEN
    AP_TERM_TAC THEN CONV_TAC WORD_BLAST) in
  REWRITE_TAC[val_high]);;

let ht_unique_loop_spec =
 `!xs pc ctx tb slots cache m p e.
    ht_weave_list slots cache m xs p e ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_unique_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read RSI s = p /\ read R9 s = e /\ read R10 s = slots /\
          read R11 s = cache /\ read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read memory s = m)
     (\s. read RIP s = word(pc+72) \/ read RIP s = word(pc+75) /\
          PAIRWISE (\x y. ~(x = y)) xs /\ ht_bool_run (LENGTH xs) tb slots m p)
     ht_unique_frame`;;

let HT_UNIQUE_LOOP = prove
 (ht_unique_loop_spec,
  let run =
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_weave_list;HT_WEAVE_KEY;ensures;PAIRWISE;LENGTH;
      ht_bool_run] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`tb:int64`;
       `p:int64`;`e:int64`;`read (bytes64 p) (m:int64->byte)`;`ht_flat_slot slots p m`;
       `ht_flat_type tb slots p m`;`ht_weave_key slots cache p m`] HT_UNIQUE_STEP) THENL
     [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;HT_WEAVE_ID;ht_flat_type;ht_flat_slot];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN ASM_REWRITE_TAC[] in
  LIST_INDUCT_TAC THENL
   [run THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC;STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_UNIQUE_KEEP) THEN
  FIRST_ASSUM(fun h ->
    HT_CHAIN_TAC(MATCH_MP (SPECL [`t:int64 list`;`pc:num`;`slots:int64`;`cache:int64`;
      `m:int64->byte`;`word_add p (word 8):int64`;`e:int64`;`ht_weave_key slots cache p m`;
      `word_add p (word 8):int64`] HT_UNIQUE_SEARCH) h)) THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_unique_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_UNIQUE_JOIN THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_UNIQUE_KEEP) THEN
  REMOVE_THEN "ih" (fun ih -> FIRST_ASSUM(fun h ->
    HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`ctx:int64`;`tb:int64`;`slots:int64`;`cache:int64`;
      `m:int64->byte`;`word_add p (word 8):int64`;`e:int64`] ih) h))) THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_unique_mc` THEN
    UNDISCH_TAC `read (memory :> bytes64 (word_add ctx (word 32))) s = tb` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC HT_UNIQUE_JOIN THEN
     EXISTS_TAC `w:x86state` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_UNIQUE_JOIN THEN
     EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let HT_UNIQUE_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_unique_mc /\ read RIP s = word(pc+72) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_merge_return`,
  REWRITE_TAC[ht_merge_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_UNIQUE_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
