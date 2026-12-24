(* Numeric scanner on untrusted octets represented as natural numbers.
   This interface returns a distance from the latest object, starting at
   zero. The table is stored in reverse declaration order. *)
let ht_digit = new_definition
 `ht_digit c <=> 48 <= c /\ c <= 57 \/ 65 <= c /\ c <= 86`;;

let ht_value = new_definition
 `ht_value c = if c <= 57 then c - 48 else c - 55`;;

let ht_short = new_definition
 `ht_short c =
   if c = 33 then 1 else if c = 64 then 2 else if c = 35 then 3 else
   if c = 36 then 4 else if c = 37 then 5 else if c = 94 then 6 else
   if c = 38 then 7 else if c = 42 then 8 else if c = 40 then 9 else
   if c = 41 then 10 else 0`;;

let ht_scan = new_recursive_definition list_RECURSION
 `(ht_scan [] a = (a,[])) /\
  (ht_scan (CONS c cs) a =
    if ht_digit c then ht_scan cs (32*a + ht_value c)
    else (a,CONS c cs))`;;

(* No empty or padded digits. A numeral may consume one separating space.
   Magnitudes >= 2^64, negatives escaping the table, and forward IDs fail. *)
let ht_magnitude = new_definition
 `ht_magnitude xs m ys <=>
    ~(xs = []) /\ ht_digit (HD xs) /\
    (?zs. ht_scan xs 0 = (m,zs) /\ m < 2 EXP 64 /\
          (HD xs = 48 ==> zs = TL xs) /\
          ys = if ~(zs = []) /\ HD zs = 32 then TL zs else zs)`;;

let ht_index = new_definition
 `ht_index n xs i ys <=>
    i < n /\ n < 2 EXP 64 /\ ~(xs = []) /\
    (ht_short (HD xs) = i+1 /\ ys = TL xs \/
     HD xs = 45 /\ ht_magnitude (TL xs) (i+1) ys \/
     ht_magnitude xs (n-1-i) ys)`;;

let ht_indices = new_recursive_definition list_RECURSION
 `(ht_indices n [] xs ys <=> xs = ys) /\
  (ht_indices n (CONS i is) xs ys <=>
    ?zs. ht_index n xs i zs /\ ht_indices n is zs ys)`;;

let HT_DIGIT = prove
 (`!c. ht_digit c ==> ht_value c < 32`,
  REWRITE_TAC[ht_digit;ht_value] THEN ARITH_TAC);;

let HT_SCAN = prove
 (`!xs a. a <= FST(ht_scan xs a) /\ LENGTH(SND(ht_scan xs a)) <= LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_scan;LE_REFL] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[LENGTH;LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `32*a + ht_value h`) THEN ARITH_TAC);;

let HT_MAGNITUDE_PROGRESS = prove
 (`!xs m ys. ht_magnitude xs m ys ==> LENGTH ys < LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_magnitude; HD; TL;ht_scan;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:num list`;`32*0 + ht_value h`] HT_SCAN) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[COND_CLAUSES]) THEN
  SUBGOAL_THEN `ht_scan t (32*0 + ht_value h) = (m,zs:num list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LENGTH_TL] THEN ARITH_TAC; ARITH_TAC]);;

let HT_INDEX = prove
 (`!n xs i ys. ht_index n xs i ys ==> i < n /\ LENGTH ys < LENGTH xs`,
  REWRITE_TAC[ht_index] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY (ASM_SIMP_TAC[LENGTH_TL] THEN
       SUBGOAL_THEN `~(LENGTH(xs:num list) = 0)` MP_TAC THENL
         [ASM_REWRITE_TAC[LENGTH_EQ_NIL]; ARITH_TAC]) THEN
  FIRST_X_ASSUM (MP_TAC o MATCH_MP HT_MAGNITUDE_PROGRESS) THEN
  ASM_SIMP_TAC[LENGTH_TL] THEN ARITH_TAC);;

let HT_INDICES = prove
 (`!n ids xs ys. ht_indices n ids xs ys ==>
    ALL (\i. i < n) ids /\ LENGTH ids + LENGTH ys <= LENGTH xs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_indices; ALL; LENGTH; ADD_CLAUSES] THENL
   [SIMP_TAC[LE_REFL];
    REPEAT GEN_TAC THEN DISCH_THEN(CHOOSE_THEN
      (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_INDEX) ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC th) THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[] THEN ARITH_TAC]);;

let HT_MAGNITUDE_UNIQUE = prove
 (`!xs m ys k zs. ht_magnitude xs m ys /\ ht_magnitude xs k zs
                   ==> m = k /\ ys = zs`,
  REWRITE_TAC[ht_magnitude] THEN MESON_TAC[PAIR_EQ]);;

let HT_INDEX_UNIQUE = prove
 (`!n xs i ys j zs. ht_index n xs i ys /\ ht_index n xs j zs
                     ==> i = j /\ ys = zs`,
  let short = prove
   (`!c. ht_digit c \/ c = 45 ==> ht_short c = 0`,
    REWRITE_TAC[ht_digit;ht_short] THEN ARITH_TAC) in
  let digit = prove
   (`!xs m ys. ht_magnitude xs m ys ==> ht_digit(HD xs) /\ ~(HD xs = 45)`,
    REWRITE_TAC[ht_magnitude;ht_digit] THEN ARITH_TAC) in
  REWRITE_TAC[ht_index] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ht_short(HD(xs:num list)) = 0` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `~(0 = i+1)`] THEN
    ASM_CASES_TAC `HD(xs:num list) = 45` THENL
     [SUBGOAL_THEN `!n ys. ~ht_magnitude xs n ys` ASSUME_TAC THENL
       [ASM_MESON_TAC[digit]; ASM_REWRITE_TAC[]] THEN
      MESON_TAC[HT_MAGNITUDE_UNIQUE;EQ_ADD_RCANCEL];
      ASM_REWRITE_TAC[] THEN MESON_TAC[HT_MAGNITUDE_UNIQUE;
        ARITH_RULE `i < n /\ j < n /\ n-1-i = n-1-j ==> i = j`]];
    SUBGOAL_THEN `~(HD(xs:num list) = 45) /\ (!n ys. ~ht_magnitude xs n ys)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[digit;short]; ASM_REWRITE_TAC[]] THEN
    MESON_TAC[EQ_ADD_RCANCEL]]);;

(* Exactly the guard needed before a 64-bit shift and add. *)
let HT_SHIFT_BOUND = prove
 (`!c a. ht_digit c ==> (32*a + ht_value c < 2 EXP 64 <=> a < 2 EXP 59)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_DIGIT) THEN ARITH_TAC);;
