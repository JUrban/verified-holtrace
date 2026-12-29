(* In memory the newest entry is last. Bindings are looked up from
   the front, while the pending pairs are removed from the back. *)
needs "../outer-proof/scheme_stack.ml";;

let HT_POLY_ZERO = prove
 (`!p. ht_cell p 0 = p`,
  REWRITE_TAC[ht_cell;MULT_CLAUSES;WORD_ADD_0]);;

let HT_POLY_SUC = prove
 (`!p n. ht_cell p (SUC n) = ht_cell (word_add p (word 8)) n`,
  REWRITE_TAC[ht_cell;ADD1;LEFT_ADD_DISTRIB;MULT_CLAUSES;WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

let HT_POLY_SNOC = prove
 (`!il types m p q.
    ht_poly_pairs types m p (APPEND il [q]) <=>
    ht_poly_pairs types m p il /\
    types (val(word_ushr (read (bytes64 (ht_cell p (LENGTH il))) m) 31)) (SND q) /\
    types (val(ht_lo31 (read (bytes64 (ht_cell p (LENGTH il))) m))) (FST q)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_poly_pairs;APPEND;LENGTH;HT_POLY_ZERO;HT_POLY_SUC] THEN
  MESON_TAC[]);;

let ht_poly_unchanged = new_definition
 `ht_poly_unchanged p d s t <=>
    !i. i < d ==> read (memory :> bytes64 (ht_cell p i)) t =
                     read (memory :> bytes64 (ht_cell p i)) s`;;

let HT_POLY_KEEP_PAIRS = prove
 (`!il types p s t.
    ht_poly_pairs types (read memory s) p il /\ ht_poly_unchanged p (LENGTH il) s t
    ==> ht_poly_pairs types (read memory t) p il`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_poly_pairs;ht_poly_unchanged;LENGTH;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "keep")) THEN
  USE_THEN "keep" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0;HT_POLY_ZERO] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_poly_unchanged;READ_COMPONENT_COMPOSE] THEN X_GEN_TAC `i:num` THEN
  REMOVE_THEN "keep" (MP_TAC o SPEC `SUC i`) THEN REWRITE_TAC[LT_SUC;HT_POLY_SUC]);;

let HT_POLY_RECORD = prove
 (`!il types p s t i j x y.
    ht_poly_pairs types (read memory s) p il /\ ht_poly_unchanged p (LENGTH il) s t /\
    read (memory :> bytes64 (ht_cell p (LENGTH il))) t = ht_pack 0 (val i) (val j) /\
    val (i:int64) < 2 EXP 31 /\ val (j:int64) < 2 EXP 31 /\ types (val i) x /\ types (val j) y
    ==> ht_poly_pairs types (read memory t) p (APPEND il [(y,x)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_POLY_SNOC;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_POLY_KEEP_PAIRS THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HT_UNPACK;ARITH_RULE `0 < 4`;MULT_CLAUSES;ADD_CLAUSES;WORD_VAL]]);;

let ht_poly_area = new_definition
 `ht_poly_area stack = word_sub stack (word 1572864):int64`;;

let ht_poly_keep = new_definition
 `ht_poly_keep stack s t <=>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    ht_protected [(ht_visit_area stack,3145728)] s t`;;

let HT_POLY_JOIN = prove
 (`!stack s t u. ht_poly_keep stack s t /\ ht_poly_keep stack t u ==> ht_poly_keep stack s u`,
  REWRITE_TAC[ht_poly_keep;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_POLY_PUSH_KEEP = prove
 (`!stack d s t. d < 196608 /\ ht_poly_write (ht_cell (ht_visit_area stack) d) R14 s t ==>
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read RCX t = read RCX s /\
    read RBP t = read RBP s /\ ht_poly_unchanged (ht_visit_area stack) d s t /\
    ht_poly_unchanged (ht_poly_area stack) 196608 s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_poly_write;ht_poly_keep;ht_claim_regs;ht_poly_unchanged;
              ht_poly_area;ht_visit_area;ht_cell] THEN HT_PROTECT_TAC);;

let HT_POLY_ADD_KEEP = prove
 (`!stack n s t. n < 196608 /\ ht_poly_write (ht_cell (ht_poly_area stack) n) RCX s t ==>
    ht_poly_keep stack s t /\ read R15 t = read R15 s /\ read R14 t = read R14 s /\
    read RBP t = read RBP s /\ ht_poly_unchanged (ht_poly_area stack) n s t /\
    ht_poly_unchanged (ht_visit_area stack) 196608 s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_poly_write;ht_poly_keep;ht_claim_regs;ht_poly_unchanged;
              ht_poly_area;ht_visit_area;ht_cell] THEN HT_PROTECT_TAC);;
