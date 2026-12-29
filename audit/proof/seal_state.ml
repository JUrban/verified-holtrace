(* The caller supplies the graph independently of the two scratch stacks.
   All control transfers use the same graph and executable. *)
needs "../../proof/seal_decode.ml";;

let ht_seal_site = new_definition
 `ht_seal_site pc stack nb tb mb names types nodes s <=>
    nonoverlapping (word pc,417) (ht_visit_area stack,3145728) /\
    !t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
       bytes_loaded t (word pc) ht_seal_mc /\ ht_goal_graph nb tb mb names types nodes t`;;

let ht_seal_state = new_definition
 `ht_seal_state pc stack nb tb mb names types nodes marks todo s <=>
    ht_seal_site pc stack nb tb mb names types nodes s /\
    read RSP s = stack /\ read RDI s = tb /\ read RSI s = mb /\ read RDX s = nb /\
    read R15 s = ht_visit_area stack /\
    read R14 s = word(LENGTH todo) /\ read RCX s = word(LENGTH marks) /\
    LENGTH todo <= 196608 /\ LENGTH marks <= 196608 /\
    ht_seal_store types nodes (read memory s) (ht_visit_area stack) todo /\
    ht_seal_store types nodes (read memory s) (ht_poly_area stack) marks`;;

let HT_SEAL_READ = prove
 (`!pc stack nb tb mb names types nodes s.
    ht_seal_site pc stack nb tb mb names types nodes s ==>
      bytes_loaded s (word pc) ht_seal_mc /\ ht_goal_graph nb tb mb names types nodes s`,
  REWRITE_TAC[ht_seal_site;ht_protected] THEN MESON_TAC[]);;

let HT_SEAL_ADVANCE = prove
 (`!pc stack nb tb mb names types nodes s t.
    ht_seal_site pc stack nb tb mb names types nodes s /\ ht_poly_keep stack s t ==>
    ht_seal_site pc stack nb tb mb names types nodes t`,
  REWRITE_TAC[ht_seal_site;ht_poly_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_SEAL_MOVE = prove
 (`!pc stack nb tb mb names types nodes marks todo s t.
    ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read R14 t = read R14 s /\
    read RCX t = read RCX s /\ read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read memory t = read memory s
    ==> ht_seal_state pc stack nb tb mb names types nodes marks todo t`,
  REWRITE_TAC[ht_seal_state] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SEAL_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_CONTINUE = prove
 (`!pc stack nb tb mb names types nodes marks todo s t.
    ht_seal_state pc stack nb tb mb names types nodes marks todo s /\ ht_poly_saved s t
    ==> ht_seal_state pc stack nb tb mb names types nodes marks todo t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEAL_MOVE THEN EXISTS_TAC `s:x86state` THEN
  ASM_SIMP_TAC[HT_POLY_SAVED] THEN RULE_ASSUM_TAC(REWRITE_RULE[ht_poly_saved]) THEN ASM_REWRITE_TAC[]);;

let HT_SEAL_TICK_KEEP = prove
 (`!s t. ht_seal_tick s t ==>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
    read R15 t = read R15 s /\ read R14 t = read R14 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ read memory t = read memory s /\
    read R8 t = read R8 s /\ read R9 t = read R9 s`,
  REWRITE_TAC[ht_seal_tick;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SEAL_POP_KEEP = prove
 (`!s t. ht_seal_pop s t ==>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
    read R15 t = read R15 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RBP t = read RBP s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_seal_pop;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SEAL_AREA = prove
 (`!stack. ht_seal_table T (ht_visit_area stack) = ht_poly_area stack`,
  REWRITE_TAC[ht_seal_table;ht_visit_area;ht_poly_area] THEN CONV_TAC WORD_RULE);;

let HT_SEAL_PUSH_KEEP = prove
 (`!stack d s t. d < 196608 /\ ht_seal_write (ht_cell (ht_visit_area stack) d) 8 R14 s t ==>
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RBP t = read RBP s /\ ht_poly_unchanged (ht_visit_area stack) d s t /\
    ht_poly_unchanged (ht_poly_area stack) 196608 s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_seal_write;ht_poly_keep;ht_claim_regs;ht_poly_unchanged;
              ht_poly_area;ht_visit_area;ht_cell] THEN HT_PROTECT_TAC);;

let HT_SEAL_TWO_KEEP = prove
 (`!stack d s t. d < 196607 /\ ht_seal_write (ht_cell (ht_visit_area stack) d) 16 R14 s t ==>
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RBP t = read RBP s /\ ht_poly_unchanged (ht_visit_area stack) d s t /\
    ht_poly_unchanged (ht_poly_area stack) 196608 s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_seal_write;ht_poly_keep;ht_claim_regs;ht_poly_unchanged;
              ht_poly_area;ht_visit_area;ht_cell] THEN HT_PROTECT_TAC);;

let HT_SEAL_ADD_KEEP = prove
 (`!stack d s t. d < 196608 /\ ht_seal_write (ht_cell (ht_poly_area stack) d) 8 RCX s t ==>
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read R14 t = read R14 s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RBP t = read RBP s /\ ht_poly_unchanged (ht_visit_area stack) 196608 s t /\
    ht_poly_unchanged (ht_poly_area stack) d s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_seal_write;ht_poly_keep;ht_claim_regs;ht_poly_unchanged;
              ht_poly_area;ht_visit_area;ht_cell] THEN HT_PROTECT_TAC);;

let HT_SEAL_INIT_KEEP = prove
 (`!stack s t. ht_seal_init stack s t ==>
    ht_poly_keep stack s t /\ read RSI t = read RSI s /\ read RDX t = read RDX s`,
  REWRITE_TAC[ht_seal_init;ht_poly_keep;ht_claim_regs;ht_visit_area] THEN HT_PROTECT_TAC);;
