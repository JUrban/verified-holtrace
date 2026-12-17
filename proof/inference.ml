(* The arity and the arena used for each ID depend on the opcode. *)
needs "../proof/streams.ml";;

let ht_one = new_definition
 `ht_one n xs = ht_bind (ht_read_index n xs)
                (\p. if SND p = [] then SOME(FST p) else NONE)`;;

let HT_ONE = prove
 (`!n xs i. ht_one n xs = SOME i <=> ht_indices n [i] xs []`,
  REWRITE_TAC[ht_one;HT_BIND;HT_OPTION_GUARD;HT_READ_INDEX;EXISTS_PAIR_THM;
              ht_indices;option_INJ] THEN MESON_TAC[]);;

let ht_single_rule = new_definition
 `ht_single_rule tms tag xs =
    ht_bind (ht_one (LENGTH tms) xs)
      (\i. if tag = 66 then SOME(HBeta (EL i tms))
           else if tag = 82 then SOME(HRefl (EL i tms))
           else if tag = 85 then SOME(HAssume (EL i tms))
           else NONE)`;;

let ht_dual_rule = new_definition
 `ht_dual_rule n tag xs =
    ht_bind (ht_read_pair n xs)
      (\p. if SND(SND p) = [] then
             let i = FST p and j = FST(SND p) in
             if tag = 69 then SOME(HComb i j)
             else if tag = 80 then SOME(HEqmp i j)
             else if tag = 86 then SOME(HTrans i j)
             else if tag = 90 then SOME(HDeduct i j) else NONE
           else NONE)`;;

let ht_abs_rule = new_definition
 `ht_abs_rule tms n xs =
     ht_bind (ht_read_index (LENGTH tms) xs)
       (\p. ht_bind (ht_one n (SND p)) (\j. SOME(HAbs (EL (FST p) tms) j)))`;;

let ht_sub_rule = new_definition
 `ht_sub_rule tys tms n tag xs =
    ht_bind (ht_read_index n xs)
      (\p. if tag = 83 then
              ht_bind (ht_read_pairs tms (SND p)) (\sub. SOME(HInst (FST p) sub))
           else if tag = 84 then
              ht_bind (ht_read_pairs tys (SND p)) (\sub. SOME(HType (FST p) sub))
           else NONE)`;;

let ht_read_inference = new_recursive_definition list_RECURSION
 `(ht_read_inference tys tms n [] = NONE) /\
  (ht_read_inference tys tms n (CONS tag xs) =
    if tag = 66 \/ tag = 82 \/ tag = 85 then ht_single_rule tms tag xs
    else if tag = 69 \/ tag = 80 \/ tag = 86 \/ tag = 90 then ht_dual_rule n tag xs
    else if tag = 70 then ht_abs_rule tms n xs
    else ht_sub_rule tys tms n tag xs)`;;

let HT_READ_ABS = prove
 (`!tms n xs r. ht_abs_rule tms n xs = SOME r <=>
     ?i j rest. ht_index (LENGTH tms) xs i rest /\
                ht_indices n [j] rest [] /\ r = HAbs (EL i tms) j`,
  REWRITE_TAC[ht_abs_rule;HT_BIND;EXISTS_PAIR_THM;HT_READ_INDEX;HT_ONE;
              option_INJ] THEN MESON_TAC[]);;


let rec ht_split_opcode = function
  [] -> ASM_REWRITE_TAC[ARITH_EQ;option_DISTINCT;option_INJ]
| c::rest ->
    ASM_CASES_TAC(mk_eq(`tag:num`,mk_small_numeral c)) THENL
     [ASM_REWRITE_TAC[ARITH_EQ;option_DISTINCT;option_INJ];ht_split_opcode rest];;

let HT_READ_DUAL = prove
 (`!n tag xs r. ht_dual_rule n tag xs = SOME r <=>
    ?i j. ht_indices n [i;j] xs [] /\
        (tag = 69 /\ r = HComb i j \/ tag = 80 /\ r = HEqmp i j \/
         tag = 86 /\ r = HTrans i j \/ tag = 90 /\ r = HDeduct i j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_dual_rule;HT_BIND;EXISTS_PAIR_THM;
    LET_DEF;LET_END_DEF;HT_READ_PAIR;HT_OPTION_GUARD] THEN
  ht_split_opcode [69;80;86;90] THEN MESON_TAC[]);;

let HT_READ_SINGLE = prove
 (`!tms tag xs r. ht_single_rule tms tag xs = SOME r <=>
     ?i. ht_indices (LENGTH tms) [i] xs [] /\
           (tag = 66 /\ r = HBeta (EL i tms) \/
            tag = 82 /\ r = HRefl (EL i tms) \/
            tag = 85 /\ r = HAssume (EL i tms))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_single_rule;HT_BIND;HT_ONE] THEN
  ht_split_opcode [66;82;85] THEN MESON_TAC[]);;

let HT_READ_SUB = prove
 (`!tys tms n tag xs r. ht_sub_rule tys tms n tag xs = SOME r <=>
      ?i rest. ht_index n xs i rest /\
        (tag = 83 /\ (?sub. ht_pairs tms sub rest /\ r = HInst i sub) \/
         tag = 84 /\ (?sub. ht_pairs tys sub rest /\ r = HType i sub))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sub_rule;HT_BIND;EXISTS_PAIR_THM;
               HT_READ_INDEX;HT_READ_PAIRS] THEN
  ht_split_opcode [83;84] THEN REWRITE_TAC[HT_BIND;HT_READ_PAIRS;option_INJ] THEN MESON_TAC[]);;

let HT_READ_INFERENCE = prove
 (`!tys tms n line r. ht_read_inference tys tms n line = SOME r <=>
                       ht_inference tys tms n line r`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `line:num list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `tag:num`
     (X_CHOOSE_THEN `xs:num list` SUBST1_TAC))) THEN
  REWRITE_TAC[ht_read_inference;ht_inference;NOT_CONS_NIL;option_DISTINCT;
              CONS_11;GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN
  ht_split_opcode [66;82;85;69;80;86;90;70] THEN
  ASM_REWRITE_TAC[HT_READ_DUAL;HT_READ_SINGLE;HT_READ_SUB;HT_READ_ABS;ARITH_EQ;
     GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2]);;
