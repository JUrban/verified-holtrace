(* The substitution comparison borrows the top 48 KiB of the projection scratch
   area. At depth d the pending d entries are also protected. *)
needs "../outer-proof/sstack.ml";;

let ht_sm_regs = new_definition
 `ht_sm_regs s t <=>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s /\ read RDX t = read RDX s /\ read R15 t = read R15 s`;;

let ht_sm_keep = new_definition
 `ht_sm_keep w d s t <=>
    ht_sm_regs s t /\ read RSI t = read RSI s /\ ht_protected [(w,3145728)] s t /\
    (!i. i < d ==> read (memory :> bytes64 (ht_cell w i)) t =
                     read (memory :> bytes64 (ht_cell w i)) s)`;;

let HT_SM_WEAK = prove
 (`!w d s t. ht_sm_keep w (SUC d) s t ==> ht_sm_keep w d s t /\
     read (memory :> bytes64 (ht_cell w d)) t = read (memory :> bytes64 (ht_cell w d)) s`,
  REWRITE_TAC[ht_sm_keep] THEN MESON_TAC[LT;LT_SUC_LE;LT_IMP_LE;LE_REFL]);;

let HT_SM_JOIN = prove
 (`!w d s t u. ht_sm_keep w d s t /\ ht_sm_keep w d t u ==> ht_sm_keep w d s u`,
  REWRITE_TAC[ht_sm_keep;ht_sm_regs;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_SM_READ = prove
 (`!s t. ht_sm_saved s t ==> read R14 t = read R14 s /\ !w d. ht_sm_keep w d s t`,
  REWRITE_TAC[ht_sm_saved;ht_sm_keep;ht_sm_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_SM_POP_KEEP = prove
 (`!s t. ht_sm_pop_frame s t ==> !w d. ht_sm_keep w d s t`,
  SUBGOAL_THEN `!s t. ht_sm_pop_frame s t ==>
    ht_sm_regs s t /\ read RSI t = read RSI s /\ read memory t = read memory s` MP_TAC THENL
   [REWRITE_TAC[ht_sm_pop_frame;ht_sm_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC;
    REWRITE_TAC[ht_sm_keep;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]]);;

let HT_SM_PUSH_KEEP = prove
 (`!w d s t. d < 393216 /\ ht_sm_push_frame w d s t ==>
    ht_sm_keep w d s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_sm_push_frame] THEN
  REWRITE_TAC[ht_sm_keep;ht_sm_regs;ht_claim_regs;ht_protected;ALL;ht_cell] THEN
  REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC);;

let ht_sm_reads = new_definition
 `ht_sm_reads pc base masks nodes named types p il s <=>
    bytes_loaded s (word pc) ht_smatch_mc /\ ht_sm_pairs nodes (read memory s) p il /\
    (!i a. nodes (val i) a ==>
       ht_lkey named types nodes (read (memory :> bytes64 (ht_key_addr base i)) s) a /\
       read (memory :> bytes32 (word_add masks (word(4 * val i)))) s =
         ht_proj_mask (ht_named_id named) a)`;;

let ht_sm_site = new_definition
 `ht_sm_site pc base masks nodes named types p il w s <=>
    nonoverlapping (word pc,254) (w,3145728) /\ ht_codes nodes /\ ht_codes types /\
    LENGTH il < 2 EXP 64 /\
    !t. ht_protected [(w,3145728)] s t ==> ht_sm_reads pc base masks nodes named types p il t`;;

let ht_sm_state = new_definition
 `ht_sm_state pc base masks nodes named types p il w d s <=>
    ht_sm_site pc base masks nodes named types p il w s /\
    read RDI s = base /\ read RSI s = masks /\ read RDX s = p /\
    read RCX s = word(LENGTH il) /\ read R8 s = word_zx (ht_smask (ht_named_id named) il) /\
    read R15 s = w /\ read R14 s = word d`;;

let HT_SM_SITE = prove
 (`!pc base masks nodes named types p il w s.
    ht_sm_site pc base masks nodes named types p il w s ==>
    ht_sm_reads pc base masks nodes named types p il s`,
  REWRITE_TAC[ht_sm_site;ht_protected] THEN MESON_TAC[]);;

let HT_SM_ADVANCE = prove
 (`!pc base masks nodes named types p il w s t.
    ht_sm_site pc base masks nodes named types p il w s /\ ht_protected [(w,3145728)] s t
    ==> ht_sm_site pc base masks nodes named types p il w t`,
  REWRITE_TAC[ht_sm_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN
  ASM_MESON_TAC[]);;

let HT_SM_RESUME = prove
 (`!pc base masks nodes named types p il w d s t j r.
    ht_sm_state pc base masks nodes named types p il w d s /\ ht_sm_keep w r s t /\
    read R14 t = word j ==> ht_sm_state pc base masks nodes named types p il w j t`,
  REWRITE_TAC[ht_sm_state;ht_sm_keep;ht_sm_regs] THEN MESON_TAC[HT_SM_ADVANCE]);;

let HT_SM_ADDR = prove
 (`!pc base masks nodes named types p il w s d.
    ht_sm_site pc base masks nodes named types p il w s /\ d < 393216
    ==> nonoverlapping (word pc,254) (ht_cell w d,8)`,
  REWRITE_TAC[ht_sm_site;ht_cell] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;
