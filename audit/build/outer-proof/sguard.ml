(* The read-only prefix checks distinctness and Boolean tags before
   any slot pair can be overwritten. *)
needs "../outer-proof/sranges.ml";;

let ht_sguard_mc = new_definition
 `ht_sguard_mc = APPEND ht_setopen_mc (APPEND ht_unique_mc ht_sopen_mc)`;;

let HT_SGUARD_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_sguard_mc <=>
           bytes_loaded s (word pc) ht_setopen_mc /\
           bytes_loaded s (word(pc+53)) ht_unique_mc /\
           bytes_loaded s (word(pc+128)) ht_sopen_mc`,
  REWRITE_TAC[ht_sguard_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_SOPEN_FRAME = prove
 (`!s t. ht_sopen_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_claim_regs;ht_sopen_frame] THEN HT_READ_FRAME_TAC);;

let HT_SOPEN_RET = prove
 (`!s t. ht_sm_return_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_claim_regs;ht_sm_return_frame] THEN HT_READ_FRAME_TAC);;

let ht_sguard_spec =
 `!pc stack ctx slots cache wire tb p count cells ends n u v ra m xs.
    n < 2 EXP 64 /\ v < 2 EXP 61 /\ 2 * count < 2 EXP 64 /\
    ht_weave_list slots cache m xs (ht_cell cells u) (ht_cell cells v) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sguard_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*count) /\
          read (memory :> bytes64 (ht_cell ends n)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(v+1))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+185) /\ read RSP s = stack /\
          read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
          read RDX s = p /\ read RCX s = word count /\
          PAIRWISE (\x y. ~(x = y)) xs /\ ht_bool_run (LENGTH xs) tb slots m (ht_cell cells u) /\
          ht_flat_type tb slots (ht_cell cells v) m = word 0)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_SGUARD = prove
 (ht_sguard_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;HT_SGUARD_BYTES;bytes_loaded;READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  UNDISCH_TAC `read memory s = m` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  let run th = HT_CHAIN_TAC th THENL
    [ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let chain th = MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN run] in
  let next t frame = X_GEN_TAC t THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP frame)) in
  let done_ = MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
     ASM_REWRITE_TAC[ht_claim_regs;GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV in
  chain (SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`cells:int64`;`ends:int64`;
    `n:num`;`u:num`;`v:num`] HT_SETOPEN) THEN
  next `s1:x86state` HT_SETOPEN_FRAME THEN
  chain (SPECL [`xs:int64 list`;`pc+53`;`ctx:int64`;`tb:int64`;`slots:int64`;`cache:int64`;
    `read memory s`;`ht_cell cells u`;`ht_cell cells v`] HT_UNIQUE_LOOP) THEN
  next `s2:x86state` HT_UNIQUE_KEEP THENL
   [run (SPECL [`pc+53`;`stack:int64`;`ra:int64`] HT_UNIQUE_REJECT) THEN
    next `z:x86state` HT_SETNO_FRAME THEN done_;ALL_TAC] THEN
  MP_TAC(SPECL [`pc+128`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;`tb:int64`;
       `p:int64`;`count:num`;`ht_cell cells v`;`read (bytes64 (ht_cell cells v)) (read memory s)`;
       `ht_flat_slot slots (ht_cell cells v) (read memory s)`;
       `ht_flat_type tb slots (ht_cell cells v) (read memory s)`] HT_SOPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;ht_flat_type;ht_flat_slot;GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `s3:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_SOPEN_FRAME)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [done_;
    run (SPECL [`pc+128`;`stack:int64`;`ra:int64`] HT_SOPEN_BAD) THEN
    next `z:x86state` HT_SOPEN_RET THEN done_]);;
