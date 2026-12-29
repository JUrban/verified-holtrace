(* The type relation and the executable bytes are invariant under
   all writes in the private work area. *)
needs "../outer-proof/scheme_memory.ml";;

let ht_poly_site = new_definition
 `ht_poly_site pc stack tb names types s <=>
    nonoverlapping (word pc,300) (ht_visit_area stack,3145728) /\ ht_codes types /\
    (!i a. types i a ==> i < 2 EXP 31) /\
    !t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
       bytes_loaded t (word pc) ht_scheme_mc /\
       (!i a. types (val i) a ==>
          ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) t) a)`;;

let ht_poly_state = new_definition
 `ht_poly_state pc stack tb names types il pending s <=>
    ht_poly_site pc stack tb names types s /\ read RSP s = stack /\ read RDI s = tb /\
    read R15 s = ht_visit_area stack /\
    read R14 s = word(LENGTH pending) /\ read RCX s = word(LENGTH il) /\
    LENGTH pending <= 196608 /\ LENGTH il <= 196608 /\
    ht_poly_pairs types (read memory s) (ht_visit_area stack) pending /\
    ht_poly_pairs types (read memory s) (ht_poly_area stack) il`;;

let HT_POLY_READ = prove
 (`!pc stack tb names types s. ht_poly_site pc stack tb names types s ==>
     bytes_loaded s (word pc) ht_scheme_mc /\
     (!i a. types (val i) a ==>
        ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`,
  REWRITE_TAC[ht_poly_site;ht_protected] THEN MESON_TAC[]);;

let HT_POLY_ADVANCE = prove
 (`!pc stack tb names types s t.
    ht_poly_site pc stack tb names types s /\ ht_poly_keep stack s t
    ==> ht_poly_site pc stack tb names types t`,
  REWRITE_TAC[ht_poly_site;ht_poly_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_POLY_MOVE = prove
 (`!pc stack tb names types il pending s t.
    ht_poly_state pc stack tb names types il pending s /\
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read R14 t = read R14 s /\
    read RCX t = read RCX s /\ read memory t = read memory s
    ==> ht_poly_state pc stack tb names types il pending t`,
  REWRITE_TAC[ht_poly_state] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_POLY_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_POLY_SAVED = prove
 (`!s t. ht_poly_saved s t ==> !stack. ht_poly_keep stack s t`,
  REWRITE_TAC[ht_poly_saved;ht_poly_keep;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_POLY_CONTINUE = prove
 (`!pc stack tb names types il pending s t.
    ht_poly_state pc stack tb names types il pending s /\ ht_poly_saved s t
    ==> ht_poly_state pc stack tb names types il pending t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_POLY_MOVE THEN EXISTS_TAC `s:x86state` THEN
  ASM_SIMP_TAC[HT_POLY_SAVED] THEN RULE_ASSUM_TAC(REWRITE_RULE[ht_poly_saved]) THEN ASM_REWRITE_TAC[]);;

let HT_POLY_ROUTE_KEEP = prove
 (`!s t. (ht_poly_ro ,, MAYCHANGE [RBP]) s t ==>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
    read R15 t = read R15 s /\ read R14 t = read R14 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_poly_ro;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_POLY_POP_KEEP = prove
 (`!s t. ht_poly_pop_frame s t ==>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
    read R15 t = read R15 s /\ read RCX t = read RCX s /\
    read RBP t = read RBP s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_poly_pop_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_POLY_STATIC = prove
 (`!stack s t. read RSP t = read RSP s /\ read RDI t = read RDI s /\ ht_claim_regs s t /\
     read memory t = read memory s ==> ht_poly_keep stack s t`,
  REWRITE_TAC[ht_poly_keep;ht_protected;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let HT_POLY_WEAK = prove
 (`!p d s t. ht_poly_unchanged p 196608 s t /\ d <= 196608 ==> ht_poly_unchanged p d s t`,
  REWRITE_TAC[ht_poly_unchanged] THEN MESON_TAC[LTE_TRANS]);;

let ht_poly_append_tac tbl =
  let held = if tbl then `il:(type#type)list` else `pending:(type#type)list` in
  let bound = if tbl then HT_POLY_ADD_KEEP else HT_POLY_PUSH_KEEP in
  REWRITE_TAC[ht_poly_state;LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let th = SPECL [`stack:int64`;mk_comb(`LENGTH:(type#type)list->num`,held);
                   `s:x86state`;`t:x86state`] bound in
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC HT_POLY_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC HT_POLY_RECORD THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`i:int64`;`j:int64`] THEN
           ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_poly_site pc stack tb names types s` THEN
           REWRITE_TAC[ht_poly_site] THEN STRIP_TAC THEN ASM_MESON_TAC[];
         MATCH_MP_TAC HT_POLY_KEEP_PAIRS THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
           MATCH_MP_TAC HT_POLY_WEAK THEN ASM_REWRITE_TAC[];
         ASM_ARITH_TAC];;

let HT_POLY_RECORD_PUSH = prove
 (`!pc stack tb names types il pending s t i j x y.
    ht_poly_state pc stack tb names types il pending s /\ LENGTH pending < 196608 /\
    ht_poly_write (ht_cell (ht_visit_area stack) (LENGTH pending)) R14 s t /\
    read R14 t = word(SUC(LENGTH pending)) /\
    read (memory :> bytes64 (ht_cell (ht_visit_area stack) (LENGTH pending))) t =
      ht_pack 0 (val(i:int64)) (val(j:int64)) /\ types (val i) x /\ types (val j) y
    ==> ht_poly_state pc stack tb names types il (APPEND pending [(y,x)]) t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  ht_poly_append_tac false);;

let HT_POLY_RECORD_ADD = prove
 (`!pc stack tb names types il pending s t i j x y.
    ht_poly_state pc stack tb names types il pending s /\ LENGTH il < 196608 /\
    ht_poly_write (ht_cell (ht_poly_area stack) (LENGTH il)) RCX s t /\
    read RCX t = word(SUC(LENGTH il)) /\
    read (memory :> bytes64 (ht_cell (ht_poly_area stack) (LENGTH il))) t =
      ht_pack 0 (val(i:int64)) (val(j:int64)) /\ types (val i) x /\ types (val j) y
    ==> ht_poly_state pc stack tb names types (APPEND il [(y,x)]) pending t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  ht_poly_append_tac true);;
