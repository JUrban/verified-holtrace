(* The shared read-only hypothesis check. Entry is a tail jump after
   checking the rule's conclusion. Return goes to the claim publisher. *)
needs "../outer-proof/setpair.ml";;

let ht_sets_mc = new_definition
 `ht_sets_mc = APPEND ht_setopen_mc
      (APPEND ht_unique_mc (APPEND ht_setpair_mc ht_weave_mc))`;;

let HT_SETS_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_sets_mc <=>
           bytes_loaded s (word pc) ht_setopen_mc /\
           bytes_loaded s (word(pc+53)) ht_unique_mc /\
           bytes_loaded s (word(pc+128)) ht_setpair_mc /\
           bytes_loaded s (word(pc+245)) ht_weave_mc`,
  REWRITE_TAC[ht_sets_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;fst HT_SETPAIR_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_SETOPEN_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SETPAIR_FRAME = prove
 (`!s t. ht_setpair_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read R9 t = read R9 s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s`,
  REWRITE_TAC[ht_claim_regs;ht_setpair_frame] THEN HT_READ_FRAME_TAC);;

let HT_SETDROP_FRAME = prove
 (`!s t. ht_setdrop_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read R9 t = read R9 s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s`,
  REWRITE_TAC[ht_claim_regs;ht_setdrop_frame] THEN HT_READ_FRAME_TAC);;

let HT_SETNO_FRAME = prove
 (`!s t. ht_merge_return s t ==> read memory t = read memory s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_claim_regs;ht_merge_return] THEN HT_READ_FRAME_TAC);;

let ht_setdrop_run_spec =
 `!pc del l r slots cache m.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_setpair_mc /\
          read RIP s = word(pc + (if del then 88 else 76)) /\
          read R10 s = slots /\ read R11 s = cache /\ read RCX s = l /\ read R8 s = r /\
          read memory s = m)
     (\s. read RIP s = word(pc+117) /\
          word_zx (word_subword (read YMM0 s) (0,128):int128) =
            (if del then ht_weave_word slots cache r m else ht_nodrop) /\
          read R15 s = (if del then ht_weave_word slots cache l m else ht_nodrop))
     ht_setdrop_frame`;;


let HT_SETDROP_RUN = prove
 (ht_setdrop_run_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let ls = ht_weave_operands `l:int64` and rs = ht_weave_operands `r:int64` in
  HT_CHAIN_TAC(SPECL [`del:bool`;`pc:num`;`slots:int64`;`cache:int64`;`l:int64`;`r:int64`;
    hd ls;hd rs;el 1 ls;el 1 rs;el 2 ls;el 2 rs;`read YMM0 s`] HT_SETDROP) THENL
   [ASM_REWRITE_TAC[HT_WEAVE_ZX;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[HT_WEAVE_WORD]);;

let ht_weave_emit_spec =
 `!del pc stack ra slots cache m f g a b h p left right q l le r re z ze.
    ht_weave_list slots cache m (ht_hcodes f a) l le /\
    ht_weave_list slots cache m (ht_hcodes f b) r re /\
    ht_weave_list slots cache m (ht_hcodes f h) z ze /\
    ht_weave_word slots cache le m = f (ht_localize left []) /\
    ht_weave_word slots cache re m = f (ht_localize right []) /\
    ht_active f g (ht_localize left []) /\ ht_active f g (ht_localize right []) /\
    ALL (ht_active f g) (ht_local_list a) /\ ALL (ht_active f g) (ht_local_list b) /\
    ALL (ht_active f g) (ht_local_list h) /\
    PAIRWISE (\x y. ~(x = y)) (ht_hcodes f h) /\
    ALL (\t. ht_wt t /\ typeof t = Bool) h /\
    ht_wt p /\ typeof p = Bool /\ q = ht_localize p [] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at pc l r z s /\
          read RCX s = le /\ read R8 s = re /\ read R9 s = ze /\
          read R10 s = slots /\ read R11 s = cache /\
          word_zx (word_subword (read YMM0 s) (0,128):int128) =
            (if del then ht_weave_word slots cache re m else ht_nodrop) /\
          read R15 s = (if del then ht_weave_word slots cache le m else ht_nodrop) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read memory s = m)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_emit_claim h p
              (if del then (ht_image a DELETE ht_localize right []) UNION
                           (ht_image b DELETE ht_localize left [])
               else ht_image a UNION ht_image b) q))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_WEAVE_EMIT = prove
 (ht_weave_emit_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ht_hcodes f a`;`ht_hcodes f b`;`ht_hcodes f h`;`l:int64`;`r:int64`;`z:int64`;
    `pc:num`;`le:int64`;`re:int64`;`ze:int64`;`slots:int64`;`cache:int64`;
    `if del then ht_weave_word slots cache re m else ht_nodrop`;
    `if del then ht_weave_word slots cache le m else ht_nodrop`;
    `m:int64->byte`;`stack:int64`;`ra:int64`] HT_WEAVE_SUBROUTINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`f:ht_local->int64`;`g:int64->ht_local`;`a:term list`;`b:term list`;
    `h:term list`;`p:term`;`if del then SOME(ht_localize right []) else NONE`;
    `if del then SOME(ht_localize left []) else NONE`;`q:ht_local`] HT_HCODES_EMIT) THEN
  FIRST_ASSUM(fun th -> if fst(strip_comb(concl th)) = `ht_weave_ok`
      then MP_TAC th else failwith "union") THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_omit;ht_omit_code_valid;ht_omit_code] THEN MESON_TAC[]);;

let ht_sets_run_spec =
 `!pc stack ctx ra slots cache cells ends tb types nodes m f g i j n
    a b h left right p q ua va ub vb u v op.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ n < 2 EXP 64 /\
    ht_range cells ends slots cache tb types nodes m f g i a left ua va /\
    ht_range cells ends slots cache tb types nodes m f g j b right ub vb /\
    ht_range cells ends slots cache tb types nodes m f g n h p u v /\
    ht_wt p /\ typeof p = Bool /\ q = ht_localize p [] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sets_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = op /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          read (memory :> bytes64 (word_add ctx (word 168))) s = word j /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_emit_claim h p
              (if op = word 90 then (ht_image a DELETE ht_localize right []) UNION
                                    (ht_image b DELETE ht_localize left [])
               else ht_image a UNION ht_image b) q))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_SETS_RUN = prove
 (ht_sets_run_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_range;HT_SETS_BYTES;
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
  chain (SPECL [`pc+128`;`ctx:int64`;`cells:int64`;`ends:int64`;`i:num`;`j:num`;
      `ua:num`;`va:num`;`ub:num`;`vb:num`;`op:int64`] HT_SETPAIR) THEN
  next `s3:x86state` HT_SETPAIR_FRAME THEN
  run (SPECL [`pc+128`;`op:int64 = word 90`;`ht_cell cells va`;`ht_cell cells vb`;
      `slots:int64`;`cache:int64`;`read memory s`] HT_SETDROP_RUN) THEN
  next `s4:x86state` HT_SETDROP_FRAME THEN
  MP_TAC(SPECL [`op:int64 = word 90`;`pc+245`;`stack:int64`;`ra:int64`;`slots:int64`;
    `cache:int64`;`read memory s`;`f:ht_local->int64`;`g:int64->ht_local`;
    `a:term list`;`b:term list`;`h:term list`;`p:term`;`left:term`;`right:term`;`q:ht_local`;
    `ht_cell cells ua`;`ht_cell cells va`;`ht_cell cells ub`;`ht_cell cells vb`;
    `ht_cell cells u`;`ht_cell cells v`] HT_WEAVE_EMIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_weave_at;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_claim_regs] THEN STRIP_TAC THEN done_);;
