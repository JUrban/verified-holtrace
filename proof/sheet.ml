(* The byte loop starts in mode 2. Mode 1 copies through the next LF,
   mode 0 skips through the next LF. No well-formedness is assumed. *)
let ht_sheet_take = new_definition
 `ht_sheet_take m c <=> m = 1 \/ m = 2 /\ (c = 65 \/ c = 67)`;;

let ht_sheet_next = new_definition
 `ht_sheet_next m c = if c = 10 then 2 else if ht_sheet_take m c then 1 else 0`;;

let ht_sheet = new_recursive_definition list_RECURSION
 `(ht_sheet (f:A->num) m [] = []) /\
  (ht_sheet f m (CONS h t) =
     let rest = ht_sheet f (ht_sheet_next m (f h)) t in
     if ht_sheet_take m (f h) then CONS h rest else rest)`;;

let HT_SHEET_MAP = prove
 (`!bs (f:A->num) m. MAP f (ht_sheet f m bs) = ht_sheet I m (MAP f bs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_sheet;I_THM;LET_DEF;LET_END_DEF;MAP] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP]);;

let HT_SHEET_LENGTH = prove
 (`!bs (f:A->num) m. LENGTH (ht_sheet f m bs) <= LENGTH bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_sheet;LET_DEF;LET_END_DEF;LENGTH;LE_REFL] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LENGTH;LE_SUC;ARITH_RULE `x <= y ==> x <= SUC y`]);;
