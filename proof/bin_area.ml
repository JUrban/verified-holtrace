(* The two intervals of live IDs. The first interval starts at 1 for
   nodes and at 0 for theorem slots. The persistent interval starts at
   2^22 in both. All comparisons use the natural value of a 32-bit word. *)
needs "../../proof/bin_terms.ml";;

let ht_bin_bounds = new_definition
 `ht_bin_bounds lo n p <=>
    lo <= n /\ n <= 4194304 /\ 4194304 <= p /\ p <= 134217728`;;

let ht_bin_live = new_definition
 `ht_bin_live lo n p (i:int32) <=>
     lo <= val i /\ val i < n \/ 4194304 <= val i /\ val i < p`;;

let ht_bin_pers = new_definition
 `ht_bin_pers (i:int32) <=> 4194304 <= val i`;;

let ht_bin_fresh = new_definition
 `ht_bin_fresh lo n p (i:int32) n' p' <=>
    ht_bin_bounds lo n p /\
    (val i = n /\ n < 4194304 /\ n' = n + 1 /\ p' = p \/
     val i = p /\ p < 134217728 /\ n' = n /\ p' = p + 1)`;;

let HT_BIN_LIVE = prove
 (`!lo n p i. ht_bin_bounds lo n p /\ ht_bin_live lo n p i
               ==> lo <= val i /\ val i < 134217728`,
  REWRITE_TAC[ht_bin_bounds;ht_bin_live] THEN ARITH_TAC);;

let HT_BIN_FRESH = prove
 (`!lo n p i n' p'. ht_bin_fresh lo n p i n' p'
    ==> ht_bin_bounds lo n' p' /\ ~ht_bin_live lo n p i /\
        (!j. ht_bin_live lo n' p' j <=> j = i \/ ht_bin_live lo n p j)`,
  REWRITE_TAC[ht_bin_fresh;ht_bin_bounds;ht_bin_live] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM (INST_TYPE [`:32`,`:N`] VAL_EQ)] THEN
  ASM_ARITH_TAC);;

let HT_BIN_RESET = prove
 (`!lo n p. ht_bin_bounds lo n p ==>
     ht_bin_bounds lo lo p /\
     (!j. ht_bin_live lo lo p j <=> ht_bin_live lo n p j /\ ht_bin_pers j)`,
  REWRITE_TAC[ht_bin_bounds;ht_bin_live;ht_bin_pers] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN ASM_ARITH_TAC);;

(* Every edge from a persistent cell goes to another persistent cell.
   A child can be looked up in the pre-state even for a brand new parent. *)
let ht_bin_child = new_definition
 `ht_bin_child n p g i j (t:ht_plain_tm) <=>
    ht_bin_live 1 n p j /\ (ht_bin_pers i ==> ht_bin_pers j) /\ g j = t`;;

let ht_bin_add = new_definition
 `ht_bin_add (g:int32->ht_plain_tm) i t j = if j = i then t else g j`;;

let HT_BIN_CHILD_ADD = prove
 (`!n p i n' p' g t z j u.
     ht_bin_fresh 1 n p i n' p' /\ ht_bin_child n p g z j u
     ==> ht_bin_child n' p' (ht_bin_add g i t) z j u`,
  REWRITE_TAC[ht_bin_child;ht_bin_add] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((j:int32) = i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BIN_FRESH]; ASM_MESON_TAC[HT_BIN_FRESH]]);;

let HT_BIN_CHILD_RESET = prove
 (`!n p g i j t. ht_bin_bounds 1 n p /\ ht_bin_pers i /\ ht_bin_child n p g i j t
                  ==> ht_bin_child 1 p g i j t`,
  REWRITE_TAC[ht_bin_child] THEN MESON_TAC[HT_BIN_RESET]);;
