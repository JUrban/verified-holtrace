(* The logical reference may revisit the same tree. An arena can cache
   these types once it proves the invariant for all initialized terms. *)
needs "../proof/types.ml";;

let ht_wt = new_recursive_definition term_RECURSION
 `(ht_wt (Var s ty) <=> T) /\
  (ht_wt (Equal ty) <=> T) /\
  (ht_wt (Select ty) <=> T) /\
  (ht_wt (Comb f x) <=>
    ht_wt f /\ ht_wt x /\ typeof f = Fun (typeof x) (codomain (typeof f))) /\
  (ht_wt (Abs s ty b) <=> ht_wt b)`;;

let HT_WT = prove
 (`!tm. ht_wt tm <=> welltyped tm`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_wt;WELLTYPED_CLAUSES] THEN
  MESON_TAC[codomain]);;

let HT_HAS_TYPE = prove
 (`!tm ty. ht_wt tm /\ typeof tm = ty <=> tm has_type ty`,
  MESON_TAC[HT_WT;WELLTYPED;WELLTYPED_LEMMA;welltyped]);;

let ht_binder = new_recursive_definition term_RECURSION
 `(ht_binder (Var s ty) b = SOME(Abs s ty b)) /\
  (ht_binder (Equal ty) b = NONE) /\
  (ht_binder (Select ty) b = NONE) /\
  (ht_binder (Comb f x) b = NONE) /\
  (ht_binder (Abs s ty body) b = NONE)`;;

let HT_BINDER = prove
 (`!v b tm. ht_binder v b = SOME tm <=>
    ?s ty. v = Var s ty /\ tm = Abs s ty b`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_binder;option_INJ;option_DISTINCT;term_INJ;term_DISTINCT] THEN
  MESON_TAC[]);;

let ht_read_const = new_definition
 `ht_read_const ty xs =
    if xs = [61] then SOME(Equal(domain ty))
    else if xs = [64] then SOME(Select(domain(domain ty))) else NONE`;;

let HT_CONST = prove
 (`!ty xs tm. tm has_type ty ==>
   (ht_read_const ty xs = SOME tm <=>
    (xs = [61] /\ (?u. tm = Equal u)) \/
    (xs = [64] /\ (?u. tm = Select u)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP WELLTYPED_LEMMA) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ht_read_const] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;CONS_11;ARITH_EQ] THEN
  MESON_TAC[typeof;domain]);;

let ht_read_node = new_definition
 `ht_read_node tms tag xs =
    ht_bind (ht_read_pair (LENGTH tms) xs)
      (\p. if SND(SND p) = [] then
             if tag = 101 then SOME(Comb (EL (FST p) tms) (EL (FST(SND p)) tms))
             else if tag = 102 then ht_binder (EL (FST p) tms) (EL (FST(SND p)) tms)
             else NONE
           else NONE)`;;

let HT_NODE = prove
 (`!tms tag xs tm. ht_read_node tms tag xs = SOME tm <=>
    ?i j. ht_indices (LENGTH tms) [i;j] xs [] /\
             (tag = 101 /\ tm = Comb (EL i tms) (EL j tms) \/
              tag = 102 /\ (?s ty. EL i tms = Var s ty /\
                                   tm = Abs s ty (EL j tms)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `tag = 101` THEN
  ASM_REWRITE_TAC[ht_read_node;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
                  HT_READ_PAIR;HT_BINDER;option_INJ;ARITH_EQ] THEN
  MESON_TAC[]);;


let ht_candidate = new_definition
 `ht_candidate tms tag ty xs =
    if tag = 99 then ht_read_const ty xs
    else if tag = 100 then ht_bind (ht_symbol xs) (\s. SOME(Var s ty))
    else ht_read_node tms tag xs`;;

let HT_CANDIDATE = prove
 (`!tms tag ty xs tm. tm has_type ty ==>
    (ht_candidate tms tag ty xs = SOME tm <=>
      (tag = 99 /\ ((xs = [61] /\ (?u. tm = Equal u)) \/
                     (xs = [64] /\ (?u. tm = Select u)))) \/
      (tag = 100 /\ (?s. ~(s = "") /\ xs = ht_text s /\ tm = Var s ty)) \/
      (?i j. ht_indices (LENGTH tms) [i;j] xs [] /\
             (tag = 101 /\ tm = Comb (EL i tms) (EL j tms) \/
              tag = 102 /\ (?s u. EL i tms = Var s u /\
                                   tm = Abs s u (EL j tms)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_candidate] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[HT_CONST;HT_BIND;HT_SYMBOL;option_INJ;HT_NODE;ARITH_EQ] THEN
  MESON_TAC[]);;

let ht_typed_node = new_definition
 `ht_typed_node tms tag ty xs =
    ht_bind (ht_candidate tms tag ty xs)
      (\tm. if ht_wt tm /\ typeof tm = ty then SOME tm else NONE)`;;

let HT_TYPED_NODE = prove
 (`!tms tag ty xs tm. ht_typed_node tms tag ty xs = SOME tm <=>
    tm has_type ty /\
     ((tag = 99 /\ ((xs = [61] /\ (?u. tm = Equal u)) \/
                     (xs = [64] /\ (?u. tm = Select u)))) \/
      (tag = 100 /\ (?s. ~(s = "") /\ xs = ht_text s /\ tm = Var s ty)) \/
      (?i j. ht_indices (LENGTH tms) [i;j] xs [] /\
             (tag = 101 /\ tm = Comb (EL i tms) (EL j tms) \/
              tag = 102 /\ (?s u. EL i tms = Var s u /\
                                   tm = Abs s u (EL j tms)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_typed_node;HT_BIND;HT_OPTION_GUARD;HT_HAS_TYPE;option_INJ] THEN
  REWRITE_TAC[CONJ_ASSOC;MESON[] `(?x:A. P x /\ x = y) <=> P y`;UNWIND_THM1;UNWIND_THM2] THEN
  ASM_CASES_TAC `tm has_type ty` THEN ASM_SIMP_TAC[HT_CANDIDATE;CONJ_ASSOC]);;

let ht_read_tmline = new_recursive_definition list_RECURSION
 `(ht_read_tmline tys tms [] = NONE) /\
  (ht_read_tmline tys tms (CONS tag args) =
     ht_bind (ht_read_index (LENGTH tys) args)
       (\p. ht_typed_node tms tag (EL (FST p) tys) (SND p)))`;;

let HT_READ_TMLINE = prove
 (`!tys tms line tm. ht_read_tmline tys tms line = SOME tm <=>
                      ht_tmline tys tms line tm`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[ht_read_tmline;ht_tmline;NOT_CONS_NIL;option_DISTINCT;CONS_11;
      HT_BIND;EXISTS_PAIR_THM;HT_READ_INDEX;HT_TYPED_NODE;
      GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2]);;


let HT_TERM_CASES = prove
 (`ht_read_tmline [Bool] [] [100;33;112] = SOME(Var "p" Bool) /\
   ht_read_tmline [Bool] [] [100;33] = NONE /\
   ht_read_tmline [Bool] [] [99;33;61] = NONE /\
   ht_read_tmline [Fun Bool (Fun Bool Bool)] [] [99;33;61] = SOME(Equal Bool) /\
   ht_read_tmline [Fun (Fun Ind Bool) Ind] [] [99;33;64] = SOME(Select Ind) /\
   ht_read_tmline [Bool] [Var "p" Bool] [101;33;33;33] = NONE /\
   ht_read_tmline [Fun Bool Bool] [Var "p" Bool] [102;33;33;33] =
        SOME(Abs "p" Bool (Var "p" Bool)) /\
   ht_read_tmline [Bool] [Var "p" Bool] [102;33;33;33] = NONE /\
   ht_read_tmline [Fun Bool Bool] [Equal Bool] [102;33;33;33] = NONE /\
   ht_read_tmline [Bool] [Var "p" Bool] [102;33;33;64] = NONE`,
  REPLICATE_TAC 10
    (REWRITE_TAC[ht_read_tmline;ht_read_index;ht_short;ht_bind;ht_typed_node;
       ht_candidate;ht_read_node;ht_read_pair;ht_symbol;ht_text;ht_char;ht_ascii;
       ht_binder;ht_read_const;ht_wt;typeof;codomain;domain;type_INJ;type_DISTINCT;
       LET_DEF;LET_END_DEF;HD;TL;LENGTH;MAP;EL;CONS_11;NOT_CONS_NIL] THEN
     CONV_TAC NUM_REDUCE_CONV));;
