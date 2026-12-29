(* The visit loop borrows the top 48 KiB of the projection scratch
   area. At depth d the pending d entries are also protected. *)
needs "../outer-proof/visit.ml";;

let ht_visit_regs = new_definition
 `ht_visit_regs s t <=>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RCX t = read RCX s /\ read R10 t = read R10 s /\
    read R11 t = read R11 s /\ read RDX t = read RDX s /\ read R15 t = read R15 s`;;

let ht_visit_keep = new_definition
 `ht_visit_keep w d s t <=>
    ht_visit_regs s t /\ read RSI t = read RSI s /\ ht_protected [(w,3145728)] s t /\
    (!i. i < d ==> read (memory :> bytes64 (ht_cell w i)) t =
                     read (memory :> bytes64 (ht_cell w i)) s)`;;

let HT_VISIT_WEAK = prove
 (`!w d s t. ht_visit_keep w (SUC d) s t ==> ht_visit_keep w d s t /\
     read (memory :> bytes64 (ht_cell w d)) t = read (memory :> bytes64 (ht_cell w d)) s`,
  REWRITE_TAC[ht_visit_keep] THEN MESON_TAC[LT;LT_SUC_LE;LT_IMP_LE;LE_REFL]);;

let HT_VISIT_JOIN = prove
 (`!w d s t u. ht_visit_keep w d s t /\ ht_visit_keep w d t u ==> ht_visit_keep w d s u`,
  REWRITE_TAC[ht_visit_keep;ht_visit_regs;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_VISIT_RO = prove
 (`!s t. ht_visit_ro s t ==> read R14 t = read R14 s /\
       !w d. ht_visit_keep w d s t`,
  REWRITE_TAC[ht_visit_keep;ht_visit_regs;ht_visit_ro;ht_claim_regs;ht_protected;
    READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `!s t. (MAYCHANGE [RIP;RAX;R8;R9;RBP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s` MP_TAC THENL
   [HT_READ_FRAME_TAC;DISCH_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_X_ASSUM (fun th -> ASSUME_TAC (MATCH_MP th h))) THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM (K ALL_TAC) THEN POP_ASSUM MP_TAC THEN HT_READ_FRAME_TAC);;

let HT_VISIT_POP_KEEP = prove
 (`!s t. ht_visit_pop_frame s t ==> !w d. ht_visit_keep w d s t`,
  SUBGOAL_THEN `!s t. ht_visit_pop_frame s t ==>
    ht_visit_regs s t /\ read RSI t = read RSI s /\ read memory t = read memory s` MP_TAC THENL
   [REWRITE_TAC[ht_visit_pop_frame;ht_visit_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC;
    REWRITE_TAC[ht_visit_keep;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]]);;

let HT_VISIT_PUSH_KEEP = prove
 (`!w d s t. d < 393216 /\ ht_visit_push_frame w d s t ==>
    ht_visit_keep w d s t /\ read RAX t = read RAX s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_visit_push_frame] THEN
  REWRITE_TAC[ht_visit_keep;ht_visit_regs;ht_claim_regs;ht_protected;ALL;ht_cell] THEN
  REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC);;

let ht_visit_site = new_definition
 `ht_visit_site pc base nodes work s <=>
    nonoverlapping (word pc,140) (work,3145728) /\ ht_codes nodes /\
    !t. ht_protected [(work,3145728)] s t ==>
        bytes_loaded t (word pc) ht_visit_mc /\
        (!i a. nodes (val i) a ==> ?ns tys.
          ht_key ns tys nodes (read (memory :> bytes64 (ht_key_addr base i)) t) a)`;;

let HT_VISIT_SITE = prove
 (`!pc base nodes work s. ht_visit_site pc base nodes work s ==>
     bytes_loaded s (word pc) ht_visit_mc /\
     (!i a. nodes (val i) a ==> ?ns tys.
        ht_key ns tys nodes (read (memory :> bytes64 (ht_key_addr base i)) s) a)`,
  REWRITE_TAC[ht_visit_site;ht_protected] THEN MESON_TAC[]);;

let HT_VISIT_ADVANCE = prove
 (`!pc base nodes work s t. ht_visit_site pc base nodes work s /\
    ht_protected [(work,3145728)] s t ==> ht_visit_site pc base nodes work t`,
  REWRITE_TAC[ht_visit_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN
  ASM_MESON_TAC[]);;

let HT_VISIT_ADDR = prove
 (`!pc base nodes work s d. ht_visit_site pc base nodes work s /\ d < 393216
    ==> nonoverlapping (word pc,140) (ht_cell work d,8)`,
  REWRITE_TAC[ht_visit_site;ht_cell] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_VISIT_ID = prove
 (`!nodes i j x y. ht_codes nodes /\ nodes (val (i:int64)) (x:term) /\ nodes (val (j:int64)) y
    ==> (i = j <=> x = y)`,
  REWRITE_TAC[ht_codes;GSYM VAL_EQ] THEN MESON_TAC[]);;
