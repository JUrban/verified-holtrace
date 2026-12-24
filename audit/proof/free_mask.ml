(* A clear bit rules out the corresponding variable. A collision can
   force extra traversal but never justifies skipping a needed close. *)
needs "../../proof/local_graph.ml";;
needs "../../proof/local_inst.ml";;

let ht_ref_mask = new_recursive_definition ht_local_ref_RECURSION
 `(ht_ref_mask h (HBound k) = word 0:int32) /\
  (ht_ref_mask h (HFree v) = word_shl (word 1) (h v MOD 32))`;;

let ht_free_mask = new_recursive_definition ht_local_RECURSION
 `(ht_free_mask h (HLeaf v) = ht_ref_mask h v) /\
  (ht_free_mask h (HEq ty) = word 0) /\
  (ht_free_mask h (HSel ty) = word 0) /\
  (ht_free_mask h (HApp x y) = word_or (ht_free_mask h x) (ht_free_mask h y)) /\
  (ht_free_mask h (HLam ty body) = ht_free_mask h body)`;;

let HT_MASK_BIT = prove
 (`!t h n. bit n (ht_free_mask h t) <=>
      ?v. ht_occurs t v /\ n = h v MOD 32`,
  MATCH_MP_TAC ht_local_INDUCT THEN
  REWRITE_TAC[ht_free_mask;ht_occurs;BIT_WORD_0;BIT_WORD_OR_ALT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_ref_mask;ht_local_ref_DISTINCT;ht_local_ref_INJ;BIT_WORD_0;
                BIT_WORD_SHL;BIT_WORD_1;DIMINDEX_32;UNWIND_THM1;UNWIND_THM2] THEN
    REPEAT GEN_TAC THEN ARITH_TAC;
    MESON_TAC[]]);;

let HT_MASK_SKIP = prove
 (`!t h v k. ~bit (h v MOD 32) (ht_free_mask h t)
     ==> ~ht_occurs t v /\ ht_close v k t = t`,
  REWRITE_TAC[HT_MASK_BIT] THEN MESON_TAC[HT_CLOSE_UNUSED]);;

let HT_MASK_CONG = prove
 (`!t h g. (!v. ht_occurs t v ==> h v = g v) ==>
       ht_free_mask h t = ht_free_mask g t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT;HT_MASK_BIT] THEN
  ASM_MESON_TAC[]);;

let ht_named_id = new_definition
 `ht_named_id (named:num->term->bool) v = @i. named i v`;;

let HT_NAMED_ID = prove
 (`!named i v. ht_codes named /\ named i v ==> ht_named_id named v = i`,
  REWRITE_TAC[ht_codes;ht_named_id] THEN MESON_TAC[SELECT_AX]);;

let HT_MASK_EXTEND = prove
 (`!t named named'.
    ht_codes named /\ ht_codes named' /\
    (!i x. named i x ==> named' i x) /\
    (!v. ht_occurs t v ==> ?i. named i v) ==>
    ht_free_mask (ht_named_id named) t = ht_free_mask (ht_named_id named') t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_MASK_CONG THEN
  ASM_MESON_TAC[HT_NAMED_ID]);;

let HT_MASK_COLLISION = prove
 (`!t h v u k. ht_occurs t u /\ ~(u = v) /\ h v MOD 32 = h u MOD 32 ==>
     bit (h v MOD 32) (ht_free_mask h (ht_close v k t))`,
  REWRITE_TAC[HT_MASK_BIT;HT_CLOSE_OCCURS] THEN MESON_TAC[]);;
