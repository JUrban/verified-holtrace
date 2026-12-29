(* The new catalog row and its companion share an immutable set of
   slices with the input. All old entries remain at the same addresses. *)
needs "../../proof/ainsert_read.ml";;

let ht_aw_more = new_definition
 `ht_aw_more rs p q a b c xs ys zs =
    CONS (p:int64,32) (CONS (q:int64,64) (APPEND (ht_aw_names a b c xs ys zs) rs))`;;

let ht_aw_ids = new_definition
 `ht_aw_ids types k vs pred st abstr absfn repfn <=>
    types (val(st:int64)) (ht_stamp k) /\
    types (val(abstr:int64)) (ht_tyapp k (MAP Tyvar vs)) /\
    types (val(absfn:int64)) (Fun (domain (typeof pred)) (ht_tyapp k (MAP Tyvar vs))) /\
    types (val(repfn:int64)) (Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof pred)))`;;

let HT_AW_IDS = prove
 (`!prior k vs pred rep s. typeof pred = Fun rep Bool ==>
    let types = ht_at_ids prior k (MAP Tyvar vs) rep s in
    ht_aw_ids types k vs pred (read R11 s) (read R14 s) (read R15 s) (read RAX s) /\
    (!i x. prior i x ==> types i x)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;ht_aw_ids;ht_at_ids;ht_asc_ids;ht_add_graph] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[domain] THEN SIMP_TAC[]);;

let HT_AW_EXTEND = prove
 (`!rs prior types ds tms p q n k absn repn vs pred j st abstr absfn repfn a b c xs ys zs s.
    ht_catalog rs prior (word_add p (word 32)) (ht_operators ds) s /\
    ht_bij_store rs prior tms (word_add q (word 64)) (FILTER ht_subset_entry ds) s /\
    (!i x. prior i x ==> types i x) /\ ht_aw_ids types k vs pred st abstr absfn repfn /\
    ht_slot tms j pred /\ j < 2 EXP 64 /\ LENGTH vs < 2 EXP 64 /\
    ht_aw_slices n absn repn a b c xs ys zs s /\
    ht_aw_rows p q a (word(LENGTH xs)) b (word(LENGTH ys)) c (word(LENGTH zs))
      (word(LENGTH vs)) (word j) st abstr absfn repfn s ==>
    let more = ht_aw_more rs p q a b c xs ys zs in
    let es = CONS (HSubset n k absn repn vs pred) ds in
    ht_catalog more types p (ht_operators es) s /\
    ht_bij_store more types tms q (FILTER ht_subset_entry es) s`,
  REWRITE_TAC[ht_aw_slices;ht_aw_rows;ht_aw_ids;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. MEM x rs ==> MEM x (ht_aw_more rs p q a b c xs ys zs)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_aw_more;MEM;MEM_APPEND] THEN SIMP_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_operators;ht_tyops;APPEND;ht_catalog;FILTER;ht_subset_entry;
    ht_bij_store;ht_op_row;ht_bij_row] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_aw_more;MEM];
    MAP_EVERY EXISTS_TAC [`a:int64`;`xs:byte list`;`val(st:int64)`] THEN
    ASM_REWRITE_TAC[WORD_VAL;REWRITE_RULE[DIMINDEX_64] (ISPEC `st:int64` VAL_BOUND)];
    REWRITE_TAC[ht_aw_more;ht_aw_names;MEM;APPEND];
    MATCH_MP_TAC HT_CATALOG_EXTEND THEN MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`prior:num->type->bool`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_aw_more;MEM];
    REWRITE_TAC[ht_bij_text] THEN EXISTS_TAC `ys:byte list` THEN ASM_REWRITE_TAC[ht_aw_more;ht_aw_names;MEM;APPEND];
    REWRITE_TAC[ht_bij_text] THEN EXISTS_TAC `zs:byte list` THEN ASM_REWRITE_TAC[ht_aw_more;ht_aw_names;MEM;APPEND];
    MATCH_MP_TAC HT_BIJ_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`prior:num->type->bool`;`tms:term list`] THEN
    ASM_REWRITE_TAC[]]);;
