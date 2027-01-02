(* The graph interface for comparison needs a typed binder ID but no
   string table. Record the four actual fields uniformly over all states
   satisfying the call invariant. *)
needs "../../proof/bin_alpha_walk.ml";;

let ht_alpha_rows = new_definition
 `ht_alpha_rows nodes nt bits live g var (table:int32->ht_plain_type) K <=>
    !i. live i ==> ?u x tx fx.
      (!s. K s ==> ht_bin_node nodes nt i u x tx fx s) /\
      ht_bin_filter bits (g i) fx /\
      (!n a. g i = HVarM (ht_user n) a ==> a = table tx) /\
      ht_seek_form live g var (\j t. T) i (g i) u x`;;

let HT_ALPHA_FORMS = prove
 (`!live g var (good:int32->ht_plain_tm->bool) i j p q u v x y.
    (!k. live k ==> val k < 134217728) /\
    ht_seek_form live g var good i p u x /\
    ht_seek_form live g var (\k t. T) j q v y /\
    ~(val u < 1610612736) /\ ht_alpha_agree u v ==>
    (?l r. live l /\ live r /\ live x /\ live y /\
       u = word_or l (word 1610612736) /\ v = word_or r (word 1610612736) /\
       p = HAppM (g l) (g x) /\ q = HAppM (g r) (g y) /\ good l (g l) /\ good x (g x)) \/
    (?l r n m a b. live l /\ live r /\ live x /\ live y /\
       u = ht_seek_mark l /\ v = ht_seek_mark r /\
       g l = HVarM (ht_user n) a /\ g r = HVarM (ht_user m) b /\
       p = HAbsM (ht_user n) a (g x) /\ q = HAbsM (ht_user m) b (g y) /\ good x (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seek_form;ht_alpha_agree] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "bound")
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (DISJ_CASES_THEN2 (X_CHOOSE_THEN `l:int32` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `n:string`
         (X_CHOOSE_THEN `a:ht_plain_type` STRIP_ASSUME_TAC))))) MP_TAC)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC] THEN
  USE_THEN "bound" (ASSUME_TAC o SPEC `l:int32`) THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 (X_CHOOSE_THEN `r:int32` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `r:int32` (X_CHOOSE_THEN `m:string`
       (X_CHOOSE_THEN `b:ht_plain_type` STRIP_ASSUME_TAC))))) MP_TAC) THENL
   [ASM_REWRITE_TAC[];
    DISCH_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`l:int32`;`r:int32`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[CONJUNCT1 HT_SEEK_MARK];
    ASM_MESON_TAC[ARITH_RULE `n < 1610612736 ==> n < 2147483648`;
      prove(`!i:int32. val i < 2147483648 ==> ~bit 31 i`,
        REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_32] (ISPEC `i:int32` MSB_VAL))] THEN ARITH_TAC)];
    USE_THEN "bound" (ASSUME_TAC o SPEC `r:int32`) THEN ASM_SIMP_TAC[HT_SEEK_MARK];
    DISCH_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`l:int32`;`r:int32`;`n:string`;`m:string`;`a:ht_plain_type`;`b:ht_plain_type`] THEN
    ASM_REWRITE_TAC[]]);;
