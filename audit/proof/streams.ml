(* A bounded decoder for the variable-length operand lists on t, S and T. *)
needs "../proof/terms.ml";;

let ht_many = new_recursive_definition num_RECURSION
 `(ht_many (readone:num list->(A#num list)option) 0 xs =
     if xs = [] then SOME [] else NONE) /\
  (ht_many readone (SUC k) xs =
     if xs = [] then SOME []
     else ht_bind (readone xs)
            (\p. ht_bind (ht_many readone k (SND p)) (\tail. SOME(CONS (FST p) tail))))`;;

let ht_stream = new_recursive_definition list_RECURSION
 `(ht_stream (readone:num list->(A#num list)option) [] xs <=> xs = []) /\
  (ht_stream readone (CONS x tail) xs <=>
     ?ys. readone xs = SOME(x,ys) /\ ht_stream readone tail ys)`;;

let ht_decreases = new_definition
 `ht_decreases (readone:num list->(A#num list)option) <=>
    !xs x ys. readone xs = SOME(x,ys) ==> LENGTH ys < LENGTH xs`;;

let HT_MANY = prove
 (`!readone. ht_decreases readone ==>
    !k xs (values:A list). LENGTH xs <= k ==>
       (ht_many readone k xs = SOME values <=> ht_stream readone values xs)`,
  GEN_TAC THEN REWRITE_TAC[ht_decreases] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x ys. ~(readone ([]:num list) = SOME(x:A,ys:num list))` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`[]:num list`;`x:A`;`ys:num list`]) THEN
    ASM_REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  INDUCT_TAC THENL
   [GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[LE;LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ht_many;ht_stream;option_INJ;NOT_CONS_NIL];
    GEN_TAC THEN GEN_TAC THEN DISCH_TAC] THEN
  ASM_CASES_TAC `xs:num list = []` THENL
   [ASM_REWRITE_TAC[ht_many;option_INJ] THEN
    STRUCT_CASES_TAC(ISPEC `values:A list` list_CASES) THEN
    ASM_REWRITE_TAC[ht_stream;NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x ys. readone (xs:num list) = SOME(x:A,ys:num list) ==> LENGTH ys <= k` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
      FIRST_ASSUM (fun rule -> MP_TAC(MATCH_MP rule th))) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `values:A list` list_CASES) THEN
  ASM_REWRITE_TAC[ht_many;HT_BIND;EXISTS_PAIR_THM;option_INJ;ht_stream;
                  NOT_CONS_NIL;CONS_11;CONJ_ASSOC] THEN
  ASM_MESON_TAC[]);;


let ht_all_indices = new_definition
 `ht_all_indices n xs = ht_many (ht_read_index n) (LENGTH xs) xs`;;

let HT_ALL_INDICES = prove
 (`!n xs ids. ht_all_indices n xs = SOME ids <=> ht_indices n ids xs []`,
  GEN_TAC THEN REWRITE_TAC[ht_all_indices] THEN
  SUBGOAL_THEN `ht_decreases (ht_read_index n)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_decreases;HT_READ_INDEX] THEN MESON_TAC[HT_INDEX];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_MANY;LE_REFL] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_stream;ht_indices;HT_READ_INDEX]);;

let ht_subpair = new_definition
 `ht_subpair (objs:A list) xs =
   ht_bind (ht_read_pair (LENGTH objs) xs)
    (\p. SOME((EL (FST(SND p)) objs,EL (FST p) objs),SND(SND p)))`;;

let HT_SUBPAIR = prove
 (`!objs xs (entry:A#A) ys. ht_subpair objs xs = SOME(entry,ys) <=>
     ?i j. ht_indices (LENGTH objs) [i;j] xs ys /\ entry = (EL j objs,EL i objs)`,
  REWRITE_TAC[ht_subpair;HT_BIND;EXISTS_PAIR_THM;HT_READ_PAIR;option_INJ;PAIR_EQ] THEN
  MESON_TAC[]);;

let HT_SUBPAIR_PROGRESS = prove
 (`!objs:A list. ht_decreases (ht_subpair objs)`,
  REWRITE_TAC[ht_decreases;HT_SUBPAIR] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_INDICES) THEN REWRITE_TAC[LENGTH] THEN
  ARITH_TAC);;

let ht_read_pairs = new_definition
 `ht_read_pairs (objs:A list) xs = ht_many (ht_subpair objs) (LENGTH xs) xs`;;

let HT_READ_PAIRS = prove
 (`!objs:A list. !pairs xs. ht_read_pairs objs xs = SOME pairs <=>
                            ht_pairs objs pairs xs`,
  REWRITE_TAC[ht_read_pairs] THEN SIMP_TAC[HT_MANY;LE_REFL;HT_SUBPAIR_PROGRESS] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_stream;HT_SUBPAIR;ht_pairs] THEN
  MESON_TAC[]);;


let ht_unlast = new_definition
 `ht_unlast (xs:term list) =
    if xs = [] then NONE else SOME (BUTLAST xs,LAST xs)`;;

let HT_UNLAST = prove
 (`!xs h p. ht_unlast xs = SOME(h,p) <=> xs = APPEND h [p]`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ht_unlast] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN
    ASM_MESON_TAC[APPEND_BUTLAST_LAST];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ht_unlast;APPEND_EQ_NIL;NOT_CONS_NIL;BUTLAST_APPEND;
                LAST_APPEND;LAST_CLAUSES;BUTLAST_CLAUSES;APPEND_NIL]]);;

let ht_read_claim = new_recursive_definition list_RECURSION
 `(ht_read_claim tms [] = NONE) /\
  (ht_read_claim tms (CONS tag args) =
   if tag = 116 then ht_bind (ht_all_indices (LENGTH tms) args)
                       (\ids. ht_unlast (MAP (\i. EL i tms) ids))
   else NONE)`;;

let HT_READ_CLAIM = prove
 (`!tms line h p. ht_read_claim tms line = SOME(h,p) <=> ht_claim tms line h p`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_read_claim;ht_claim;HT_OPTION_GUARD;HT_BIND;HT_UNLAST;
    HT_ALL_INDICES;NOT_CONS_NIL;option_DISTINCT;CONS_11;GSYM CONJ_ASSOC;
    RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2]);;

let HT_STREAM_CASES = prove
 (`ht_read_claim [Var "p" Bool] [116;33;33] = SOME([Var "p" Bool],Var "p" Bool) /\
   ht_read_claim [Var "p" Bool] [116] = NONE /\
   ht_read_claim [Var "p" Bool] [116;33;64] = NONE /\
   ht_read_pairs [Ind;Bool] [33;64] = SOME [(Bool,Ind)] /\
   ht_read_pairs [Ind;Bool] [33;64;33] = NONE /\
   ht_read_pairs [Ind;Bool] [] = SOME []`,
  REPLICATE_TAC 12
   (REWRITE_TAC[ht_read_claim;ht_all_indices;ht_read_pairs;ht_many;ht_subpair;
      ht_read_pair;ht_read_index;ht_short;ht_bind;ht_unlast;LENGTH;HD;TL;EL;
      NOT_CONS_NIL;MAP;BUTLAST_CLAUSES;LAST_CLAUSES;ONE;TWO;ARITH_RULE `3 = SUC 2`] THEN CONV_TAC NUM_REDUCE_CONV));;
