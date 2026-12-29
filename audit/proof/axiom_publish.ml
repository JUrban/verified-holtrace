(* The X path consumes exactly three additional bytes before appending
   the checked theorem via the same archive writer as definitions. *)
needs "../../proof/axiom_choose.ml";;
needs "../outer-proof/opaque_theorem.ml";;

let HT_XA_BAD = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3573) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2;3] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_xa_shift_frame = new_definition
 `ht_xa_shift_frame =
    MAYCHANGE [RIP;R12;R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_XA_SHIFT_KEEP = prove
 (`!s t. ht_xa_shift_frame s t ==>
    read RSP t = read RSP s /\ read RBX t = read RBX s /\ read R14 t = read R14 s /\
    read memory t = read memory s`,
  REWRITE_TAC[ht_xa_shift_frame] THEN HT_READ_FRAME_TAC);;

let HT_XA_SHIFT = prove
 (`!pc a n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3560) /\
          read R12 s = a /\ read R13 s = word(SUC(SUC(SUC n))))
     (\s. read RIP s = word(pc+655) /\ read R12 s = word_add a (word 3) /\ read R13 s = word n)
     ht_xa_shift_frame`,
  REWRITE_TAC[ht_xa_shift_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2;3] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_RULE);;

let HT_XA_DATA = prove
 (`!pc stack ra ctx cells ends used room limit tms db s t.
    ht_ot_data pc stack ra ctx cells ends used room limit tms db s /\
    read memory t = read memory s ==>
    ht_ot_data pc stack ra ctx cells ends used room limit tms db t`,
  REWRITE_TAC[ht_ot_data;bytes_loaded;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE]);;

let ht_xa_effect = new_definition
 `ht_xa_effect ctx cells ends room limit s t <=>
    read RBX t = read RBX s /\
    ht_protected [(word_add ctx (word 176),8);(word_add ctx (word 392),8);
                  (cells,8*room);(ends,8*(limit+1))] s t`;;

let ht_xa_publish_spec =
 `!pc stack ra ctx cells ends used room limit tms db i p a n.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_slot tms i p ==>
    ensures x86
     (\s. ht_ot_data pc stack ra ctx cells ends used room limit tms db s /\
          read RIP s = word(pc+3560) /\ read RSP s = stack /\ read RBX s = ctx /\ read R14 s = word i /\
          read R12 s = a /\ read R13 s = word(SUC(SUC(SUC n))))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R12 s = word_add a (word 3) /\ read R13 s = word n /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) tms (CONS ([],p) db) s))
     (ht_xa_effect ctx cells ends room limit)`;;

let HT_XA_PUBLISH = prove
 (ht_xa_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`n:num`] HT_XA_SHIFT) THENL
   [ASM_MESON_TAC[ht_ot_data];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_XA_SHIFT_KEEP)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_ot_data] (MATCH_MP HT_XA_DATA (CONJ h k))))) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`room:num`;`limit:num`;`tms:term list`;`db:(term list#term) list`;`i:num`;`p:term`] HT_OB_COMMIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ob_effect;ht_claim_regs])) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_xa_effect] THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_protected] o check (fun h -> fst(strip_comb(concl h)) = `ht_protected`)) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]);;
