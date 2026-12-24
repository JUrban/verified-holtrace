(* Use idempotence of union to check one parent against the candidate. *)
needs "../outer-proof/sets.ml";;

let ht_setone_mc = define_assert_from_elf "ht_setone_mc" "../setone.o"
 ([0x48;0x8b;0x87;0xc8;0x00;0x00;0x00;0x48;0x8b;0xaf;0xb8;0x00;
   0x00;0x00;0x4c;0x8b;0xbf;0xa8;0x00;0x00;0x00;0x4a;0x8b;0x34;
   0xf8;0x4e;0x8b;0x44;0xf8;0x08;0x48;0x8d;0x74;0xf5;0x00;0x4e;
   0x8d;0x44;0xc5;0xf8;0x48;0x89;0xf7;0x4c;0x89;0xc1;0x49;0xc7;
   0xc7;0xfe;0xff;0xff;0xff;0x66;0x49;0x0f;0x6e;0xc7]);;

let HT_SETONE_EXEC = X86_MK_EXEC_RULE ht_setone_mc;;

let ht_setone_frame = new_definition
 `ht_setone_frame = MAYCHANGE [RIP;RAX;RBP;R15;RDI;RSI;RCX;R8] ,,
                      MAYCHANGE [ZMM0] ,, MAYCHANGE [events]`;;

let ht_setone_spec =
 `!pc ctx cells ends j u v vec. j < 2 EXP 64 /\ v < 2 EXP 61 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_setone_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read YMM0 s = vec /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (ht_cell ends j)) s = word u /\
          read (memory :> bytes64 (ht_cell ends (SUC j))) s = word(v+1))
     (\s. read RIP s = word(pc+58) /\
          read RDI s = ht_cell cells u /\ read RCX s = ht_cell cells v /\
          read RSI s = ht_cell cells u /\ read R8 s = ht_cell cells v /\
          word_zx (word_subword (read YMM0 s) (0,128):int128) = ht_nodrop /\
          read R15 s = ht_nodrop)
     ht_setone_frame`;;

let HT_SETONE = prove
 (ht_setone_spec,
  REWRITE_TAC[ht_cell;ht_setone_frame;ht_nodrop;ARITH_RULE `8*SUC j=8*j+8`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j /\ val(word(v+1):int64) = v+1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SETONE_EXEC (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[
     ARITH_RULE `8*(v+1)+18446744073709551608=8*v+18446744073709551616`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  (CONV_TAC WORD_RULE ORELSE CONV_TAC WORD_BLAST));;

let HT_SETONE_FRAME = prove
 (`!s t. ht_setone_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read R9 t = read R9 s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s`,
  REWRITE_TAC[ht_claim_regs;ht_setone_frame] THEN HT_READ_FRAME_TAC);;

let ht_abssets_mc = new_definition
 `ht_abssets_mc = APPEND ht_setopen_mc
      (APPEND ht_unique_mc (APPEND ht_setone_mc ht_weave_mc))`;;

let HT_ABSSETS_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_abssets_mc <=>
           bytes_loaded s (word pc) ht_setopen_mc /\
           bytes_loaded s (word(pc+53)) ht_unique_mc /\
           bytes_loaded s (word(pc+128)) ht_setone_mc /\
           bytes_loaded s (word(pc+186)) ht_weave_mc`,
  REWRITE_TAC[ht_abssets_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;fst HT_SETONE_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_abssets_run_spec =
 `!pc stack ctx ra slots cache cells ends tb types nodes m f g j n
    b h right p q ub vb u v.
    j < 2 EXP 64 /\ n < 2 EXP 64 /\
    ht_range cells ends slots cache tb types nodes m f g j b right ub vb /\
    ht_range cells ends slots cache tb types nodes m f g n h p u v /\
    ht_wt p /\ typeof p = Bool /\ q = ht_localize p [] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_abssets_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_emit_claim h p (ht_image b) q))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_ABSSETS_RUN = prove
 (ht_abssets_run_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_range;HT_ABSSETS_BYTES;
    bytes_loaded;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  UNDISCH_TAC `read memory s = m` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  let run th = HT_CHAIN_TAC th THENL
    [ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let chain th = MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN run] in
  let next t frame = X_GEN_TAC t THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP frame)) in
  let done_ = MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
     ASM_REWRITE_TAC[ht_claim_regs] in
  chain (SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`cells:int64`;`ends:int64`;
    `n:num`;`u:num`;`v:num`] HT_SETOPEN) THEN
  next `s1:x86state` HT_SETOPEN_FRAME THEN
  chain (SPECL [`ht_hcodes f h`;`pc+53`;`ctx:int64`;`tb:int64`;`slots:int64`;`cache:int64`;
    `read memory s`;`ht_cell cells u`;`ht_cell cells v`] HT_UNIQUE_LOOP) THEN
  next `s2:x86state` HT_UNIQUE_KEEP THENL
   [run (SPECL [`pc+53`;`stack:int64`;`ra:int64`] HT_UNIQUE_REJECT) THEN
    next `z:x86state` HT_SETNO_FRAME THEN done_;ALL_TAC] THEN
  chain (SPECL [`pc+128`;`ctx:int64`;`cells:int64`;`ends:int64`;`j:num`;
      `ub:num`;`vb:num`;`read YMM0 s2`] HT_SETONE) THEN
  next `s3:x86state` HT_SETONE_FRAME THEN
  MP_TAC(SPECL [`F`;`pc+186`;`stack:int64`;`ra:int64`;`slots:int64`;
    `cache:int64`;`read memory s`;`f:ht_local->int64`;`g:int64->ht_local`;
    `b:term list`;`b:term list`;`h:term list`;`p:term`;`right:term`;`right:term`;`q:ht_local`;
    `ht_cell cells ub`;`ht_cell cells vb`;`ht_cell cells ub`;`ht_cell cells vb`;
    `ht_cell cells u`;`ht_cell cells v`] HT_WEAVE_EMIT) THEN REWRITE_TAC[UNION_IDEMPOT] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_weave_at;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_claim_regs] THEN STRIP_TAC THEN done_);;
