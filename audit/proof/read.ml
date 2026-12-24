(* Total decoding functions. Accumulation uses unbounded naturals.
   All machine-facing comparisons are justified by prior bounds. *)
needs "../proof/numbers.ml";;

let HT_SCAN_SUFFIX = prove
 (`!xs a. ?ds. xs = APPEND ds (SND(ht_scan xs a)) /\ ALL ht_digit ds`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[ht_scan] THENL
   [EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND;ALL];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `32*a + ht_value h`) THEN
      DISCH_THEN(X_CHOOSE_THEN `ds:num list` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `CONS (h:num) ds` THEN REWRITE_TAC[APPEND;ALL;CONS_11] THEN ASM_MESON_TAC[];
      EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND;ALL]]]);;

let HT_SCAN_ZERO = prove
 (`!xs a. LENGTH(SND(ht_scan xs a)) = LENGTH xs <=> SND(ht_scan xs a) = xs`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC;SIMP_TAC[]] THEN
  MP_TAC(SPECL [`xs:num list`;`a:num`] HT_SCAN_SUFFIX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:num list` (CONJUNCTS_THEN2 (fun th ->
    ASSUME_TAC th THEN MP_TAC(AP_TERM `LENGTH:num list->num` th)) ASSUME_TAC)) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ds:num list = []` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;ASM_MESON_TAC[APPEND]]);;

let ht_skip = new_definition
 `ht_skip zs = if ~(zs = []) /\ HD zs = 32 then TL zs else zs`;;

let ht_read_mag = new_definition
 `ht_read_mag xs =
    if xs = [] then NONE else
    let m,zs = ht_scan xs 0 in
    if LENGTH zs < LENGTH xs /\ m < 2 EXP 64 /\
       (HD xs = 48 ==> LENGTH zs = LENGTH(TL xs))
    then SOME(m,ht_skip zs) else NONE`;;

let HT_READ_MAG = prove
 (`!xs m ys. ht_read_mag xs = SOME(m,ys) <=> ht_magnitude xs m ys`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_read_mag;ht_magnitude;NOT_CONS_NIL;option_DISTINCT;HD;TL;
              ht_scan;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;REWRITE_TAC[LENGTH;LT_REFL;option_DISTINCT]] THEN
  MP_TAC(SPECL [`t:num list`;`32*0+ht_value h`] HT_SCAN) THEN
  MP_TAC(SPECL [`t:num list`;`32*0+ht_value h`] HT_SCAN_ZERO) THEN
  STRUCT_CASES_TAC(ISPEC `ht_scan t (32*0+ht_value h)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LENGTH;PAIR_EQ;LT_SUC_LE;ht_skip] THEN
  DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let ht_adjust = new_recursive_definition option_RECURSION
 `(ht_adjust n neg NONE = NONE) /\
  (ht_adjust n neg (SOME (p:num#num list)) =
     if neg then if FST p = 0 \/ n < FST p then NONE
                 else SOME (FST p - 1,SND p)
     else if FST p < n then SOME (n-1-FST p,SND p)
          else NONE)`;;

let ht_read_index = new_definition
 `ht_read_index n xs =
   if xs = [] \/ 2 EXP 64 <= n then NONE
   else if ~(ht_short(HD xs) = 0) then
     if n < ht_short(HD xs) then NONE else SOME(ht_short(HD xs)-1,TL xs)
   else if HD xs = 45 then ht_adjust n T (ht_read_mag (TL xs))
   else ht_adjust n F (ht_read_mag xs)`;;

let HT_ADJUST_NEG = prove
 (`!n p i (ys:num list). ht_adjust n T p = SOME(i,ys) <=>
              i < n /\ p = SOME(i+1,ys)`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_adjust;option_DISTINCT;FORALL_PAIR_THM;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_CASES_TAC `p2:num list = ys` THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN ASM_ARITH_TAC);;

let HT_ADJUST_POS = prove
 (`!n p i (ys:num list). ht_adjust n F p = SOME(i,ys) <=>
              i < n /\ p = SOME(n-1-i,ys)`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_adjust;option_DISTINCT;FORALL_PAIR_THM;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_CASES_TAC `p2:num list = ys` THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN ASM_ARITH_TAC);;


let HT_MAG_HEAD = prove
 (`!xs m ys. ht_magnitude xs m ys
             ==> ht_short(HD xs) = 0 /\ ~(HD xs = 45)`,
  let rule = prove
   (`!c. ht_digit c ==> ht_short c = 0 /\ ~(c = 45)`,
    REWRITE_TAC[ht_digit;ht_short] THEN ARITH_TAC) in
  REWRITE_TAC[ht_magnitude] THEN MESON_TAC[rule]);;

let HT_READ_INDEX = prove
 (`!n xs i ys. ht_read_index n xs = SOME(i,ys) <=> ht_index n xs i ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_index;ht_index] THEN
  ASM_CASES_TAC `xs:num list = []` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `n < 2 EXP 64` THEN
  ASM_REWRITE_TAC[GSYM NOT_LT;option_DISTINCT] THEN
  ASM_CASES_TAC `ht_short(HD(xs:num list)) = 0` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `~(0 = i+1)`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_ADJUST_NEG;HT_ADJUST_POS;HT_READ_MAG] THEN
    ASM_MESON_TAC[HT_MAG_HEAD];
    SUBGOAL_THEN `~(HD(xs:num list) = 45) /\ (!m zs. ~ht_magnitude xs m zs)`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_MAG_HEAD;REWRITE_CONV[ht_short] `ht_short 45`
                   |> CONV_RULE NUM_REDUCE_CONV];
      ASM_REWRITE_TAC[]] THEN
    COND_CASES_TAC THEN ASM_CASES_TAC `ys = TL(xs:num list)` THEN
    ASM_REWRITE_TAC[option_INJ;option_DISTINCT;PAIR_EQ] THEN
    ASM_MESON_TAC[ARITH_RULE `~(k=0) ==> (~(n < k) /\ k - 1 = i <=> i < n /\ k = i+1)`;
                  ARITH_RULE `n < k ==> ~(i < n /\ k = i+1)`]]);;

let ht_bind = new_recursive_definition option_RECURSION
 `(ht_bind (NONE:A option) (f:A->B option) = NONE) /\
  (ht_bind (SOME a) f = f a)`;;

let HT_BIND = prove
 (`!p f v. ht_bind p f = SOME v <=> ?x. p = SOME x /\ f x = SOME v`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_bind;option_DISTINCT;option_INJ;UNWIND_THM1;UNWIND_THM2]);;

let ht_read_indices = new_recursive_definition num_RECURSION
 `(ht_read_indices n 0 xs = SOME([]:num list,xs)) /\
  (ht_read_indices n (SUC k) xs =
    ht_bind (ht_read_index n xs)
      (\p. ht_bind (ht_read_indices n k (SND p))
                 (\q. SOME(CONS (FST p) (FST q),SND q))))`;;

let HT_READ_INDICES = prove
 (`!n k ids xs ys. ht_read_indices n k xs = SOME(ids,ys) <=>
                   LENGTH ids = k /\ ht_indices n ids xs ys`,
  GEN_TAC THEN INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ht_read_indices;ht_indices;LENGTH;
      NOT_SUC;option_INJ;PAIR_EQ;NOT_CONS_NIL];
    ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `ids:num list` list_CASES) THEN
  ASM_REWRITE_TAC[ht_read_indices;HT_BIND;EXISTS_PAIR_THM;HT_READ_INDEX;
     option_INJ;PAIR_EQ;CONS_11;NOT_CONS_NIL;LENGTH;NOT_SUC;SUC_INJ;ht_indices] THEN
  MESON_TAC[]);;


let ht_drop = new_recursive_definition num_RECURSION
 `(ht_drop 0 (xs:num list) = xs) /\
  (ht_drop (SUC n) xs = ht_drop n (TL xs))`;;

let HT_DROP = prove
 (`!xs ys. ht_drop (LENGTH xs) (APPEND xs ys) = ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;ht_drop;TL]);;

let HT_SCAN_DROP = prove
 (`!xs a. ht_drop (LENGTH xs - LENGTH(SND(ht_scan xs a))) xs =
          SND(ht_scan xs a)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`xs:num list`;`a:num`] HT_SCAN_SUFFIX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:num list`
   (CONJUNCTS_THEN2 (fun th ->
     GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
     GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [AP_TERM `LENGTH:num list->num` th])
    ASSUME_TAC)) THEN
  REWRITE_TAC[LENGTH_APPEND;ADD_SUB;HT_DROP]);;

(* Interpret a pair of machine results. A failed or empty scan cannot
   be confused with the valid digit zero. *)
let ht_from_scan = new_definition
 `ht_from_scan xs acc left =
    if left < LENGTH xs /\ acc < 2 EXP 64 /\
       (HD xs = 48 ==> left = LENGTH(TL xs))
    then SOME(acc,ht_skip (ht_drop (LENGTH xs - left) xs))
    else NONE`;;

let HT_FROM_SCAN = prove
 (`!xs. ht_from_scan xs (FST(ht_scan xs 0)) (LENGTH(SND(ht_scan xs 0))) =
         ht_read_mag xs`,
  GEN_TAC THEN REWRITE_TAC[ht_read_mag;ht_from_scan;HT_SCAN_DROP] THEN
  ASM_CASES_TAC `xs:num list = []` THENL
   [ASM_REWRITE_TAC[ht_scan;LENGTH;LT_REFL];
    ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(ISPEC `ht_scan xs 0` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF]]);;

let HT_FAILED_SCAN = prove
 (`!xs v. LENGTH xs < 2 EXP 64 - 1 /\ ~(FST(ht_scan xs 0) < 2 EXP 64)
         ==> ht_from_scan xs v (2 EXP 64 - 1) = ht_read_mag xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM HT_FROM_SCAN;ht_from_scan] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `n < k ==> ~(k < n)`]);;


(* Absolute, relative and shortcut forms from the version 1 examples,
   plus zero, padding, empty, missing magnitude, forward and overflow. *)
let HT_READ_CASES = prove
 (`ht_read_indices 10000 3 [56;79;71;45;66;41;33] = SOME([1023;10;9],[33]) /\
   ht_read_index 2 [48;32;49] = SOME(1,[49]) /\
   ht_read_index 1 [] = NONE /\
   ht_read_index 1 [45] = NONE /\
   ht_read_index 1 [45;48] = NONE /\
   ht_read_index 1 [48;48] = NONE /\
   ht_read_index 1 [49] = NONE /\
   ht_read_index 1 [64] = NONE /\
   ht_read_index 0 [33] = NONE /\
   ht_read_index (2 EXP 64) [33] = NONE /\
   ht_read_mag [71;48;48;48;48;48;48;48;48;48;48;48;48] = NONE`,
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`;TWO;ONE;ht_read_indices] THEN
  REPLICATE_TAC 8
   (REWRITE_TAC[ht_read_index;ht_short;ht_read_mag;ht_scan;ht_digit;ht_value;
                HD;TL;LENGTH;NOT_CONS_NIL;LET_DEF;LET_END_DEF;ht_skip;
                ht_bind;ht_adjust] THEN CONV_TAC NUM_REDUCE_CONV));;
