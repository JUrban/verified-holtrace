(* Candidate filter for the typed engine. This is a specification-level
   argument. The assembly and store refinement are separate obligations.
   Only user variables can be binders or sources of term substitution. *)
needs "x86/proofs/base.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/project_filter.ml";;
needs "../../proof/simage.ml";;
needs "../../proof/named.ml";;

let ht_variable_ref = new_recursive_definition ht_local_ref_RECURSION
 `(ht_variable_ref h (HBound k) = word 0:int32) /\
  (ht_variable_ref h (HFree v) =
    if ht_user_var v then ht_ref_mask h (HFree v) else word 0)`;;

let ht_variable_mask = new_recursive_definition ht_local_RECURSION
 `(ht_variable_mask m h (HLeaf v) = ht_variable_ref h v) /\
  (ht_variable_mask m h (HEq ty) = word 0) /\
  (ht_variable_mask m h (HSel ty) = word 0) /\
  (ht_variable_mask m h (HApp x y) =
     word_or (ht_variable_mask m h x) (ht_variable_mask m h y)) /\
  (ht_variable_mask m h (HLam ty body) =
     word_or (ht_variable_mask m h body) (word(2 EXP m)))`;;

let HT_VARIABLE_MASK_BIT = prove
 (`!t m h n. m < 32 ==>
    (bit n (ht_variable_mask m h t) <=>
     (?v. ht_occurs t v /\ ht_user_var v /\ n = h v MOD 32) \/
     (n = m /\ ht_has_lam t))`,
  MATCH_MP_TAC ht_local_INDUCT THEN
  REWRITE_TAC[ht_variable_mask;ht_occurs;ht_has_lam;BIT_WORD_0;
              BIT_WORD_OR_ALT;BIT_WORD_POW2;DIMINDEX_32] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_variable_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ;
                BIT_WORD_0;UNWIND_THM1;UNWIND_THM2] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ht_ref_mask;BIT_WORD_0;BIT_WORD_SHL;BIT_WORD_1;DIMINDEX_32] THEN
    ARITH_TAC;
    MESON_TAC[];
    MESON_TAC[]]);;

let HT_VARIABLE_MASK_CONST = prove
 (`!s ty m h. ht_variable_mask m h (HLeaf(HFree(Var (ht_const s) ty))) = word 0`,
  REWRITE_TAC[ht_variable_mask;ht_variable_ref;HT_CONST_RIGID]);;

let HT_VARIABLE_MASK_ZERO = prove
 (`!t m h. m < 32 /\ ~ht_has_lam t /\
           (!v. ht_occurs t v ==> ~ht_user_var v)
           ==> ht_variable_mask m h t = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WORD_EQ_BITS_ALT;HT_VARIABLE_MASK_BIT;BIT_WORD_0] THEN
  ASM_MESON_TAC[]);;

let HT_VARIABLE_MASK_CLOSE = prove
 (`!t m h v k. m < 32 /\ ht_user_var v /\
                ~bit (h v MOD 32) (ht_variable_mask m h t)
                ==> ~ht_occurs t v /\ ht_close v k t = t`,
  MESON_TAC[HT_VARIABLE_MASK_BIT;HT_CLOSE_UNUSED]);;

let HT_SIMAGE_RIGID = prove
 (`!il v. ALL (\p. ht_user_var (SND p)) il /\ ~ht_user_var v
           ==> ht_simage il v = HLeaf (HFree v)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ALL;ht_simage] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[]);;

let HT_VARIABLE_MASK_REPLACE = prove
 (`!t m h il. m < 32 /\ ALL (\p. ht_user_var (SND p)) il /\
               word_and (ht_variable_mask m h t) (ht_smask h il) = word 0
               ==> ht_lreplace (ht_simage il) t = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_SIMAGE_ID] THEN
  MATCH_MP_TAC HT_REPLACE_CONG THEN REWRITE_TAC[ht_simage] THEN
  X_GEN_TAC `v:term` THEN DISCH_TAC THEN ASM_CASES_TAC `ht_user_var v` THENL
   [MATCH_MP_TAC HT_SMASK_MISS THEN EXISTS_TAC `h:term->num` THEN
    UNDISCH_TAC `word_and (ht_variable_mask m h t) (ht_smask h il) = word 0` THEN
    DISCH_THEN(MP_TAC o AP_TERM `bit ((h:term->num) v MOD 32):int32->bool`) THEN
    ASM_SIMP_TAC[BIT_WORD_0;BIT_WORD_AND_ALT;HT_VARIABLE_MASK_BIT] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_SIMAGE_RIGID THEN ASM_REWRITE_TAC[]]);;

let HT_VARIABLE_MASK_DIRECT = prove
 (`!t m h. m < 32 /\ ~bit m (ht_variable_mask m h (ht_localize t []))
           ==> ht_plain_local (ht_localize t [])`,
  REWRITE_TAC[HT_PROJ_PLAIN] THEN MESON_TAC[HT_VARIABLE_MASK_BIT]);;

let HT_VARIABLE_MASK_EXTEND = prove
 (`!t m named named'.
    m < 32 /\ ht_codes named /\ ht_codes named' /\
    (!i x. named i x ==> named' i x) /\
    (!v. ht_occurs t v ==> ?i. named i v) ==>
    ht_variable_mask m (ht_named_id named) t =
    ht_variable_mask m (ht_named_id named') t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. ht_occurs t v ==> ht_named_id named v = ht_named_id named' v`
    ASSUME_TAC THENL [ASM_MESON_TAC[HT_NAMED_ID];ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_EQ_BITS_ALT;HT_VARIABLE_MASK_BIT] THEN ASM_MESON_TAC[]);;

(* Apply the test again at every child. In particular a hit at the root
   of a formula does not preclude skipping a closed numeral below it. *)
let ht_vclose = new_recursive_definition ht_local_RECURSION
 `(ht_vclose m h v k (HLeaf r) =
    if bit (h v MOD 32) (ht_variable_mask m h (HLeaf r))
    then HLeaf(ht_close_ref v k r) else HLeaf r) /\
  (ht_vclose m h v k (HEq ty) = HEq ty) /\
  (ht_vclose m h v k (HSel ty) = HSel ty) /\
  (ht_vclose m h v k (HApp x y) =
    if bit (h v MOD 32) (ht_variable_mask m h (HApp x y))
    then HApp (ht_vclose m h v k x) (ht_vclose m h v k y) else HApp x y) /\
  (ht_vclose m h v k (HLam ty body) =
    if bit (h v MOD 32) (ht_variable_mask m h (HLam ty body))
    then HLam ty (ht_vclose m h v (SUC k) body) else HLam ty body)`;;

let HT_VCLOSE = prove
 (`!t m h v k. m < 32 /\ ht_user_var v
               ==> ht_vclose m h v k t = ht_close v k t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_vclose] THEN
  TRY(COND_CASES_TAC THENL [ALL_TAC;ASM_MESON_TAC[HT_VARIABLE_MASK_CLOSE]]) THEN
  ASM_SIMP_TAC[ht_close]);;

let ht_vreplace = new_recursive_definition ht_local_RECURSION
 `(ht_vreplace m h il (HLeaf r) =
    if word_and (ht_variable_mask m h (HLeaf r)) (ht_smask h il) = word 0
    then HLeaf r else ht_lreplace_ref (ht_simage il) r) /\
  (ht_vreplace m h il (HEq ty) = HEq ty) /\
  (ht_vreplace m h il (HSel ty) = HSel ty) /\
  (ht_vreplace m h il (HApp x y) =
    if word_and (ht_variable_mask m h (HApp x y)) (ht_smask h il) = word 0
    then HApp x y else HApp (ht_vreplace m h il x) (ht_vreplace m h il y)) /\
  (ht_vreplace m h il (HLam ty body) =
    if word_and (ht_variable_mask m h (HLam ty body)) (ht_smask h il) = word 0
    then HLam ty body else HLam ty (ht_vreplace m h il body))`;;

let HT_VREPLACE = prove
 (`!t m h il. m < 32 /\ ALL (\p. ht_user_var (SND p)) il
              ==> ht_vreplace m h il t = ht_lreplace (ht_simage il) t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_vreplace] THEN
  TRY(COND_CASES_TAC THENL [ASM_MESON_TAC[HT_VARIABLE_MASK_REPLACE];ALL_TAC]) THEN
  ASM_SIMP_TAC[ht_lreplace]);;

let HT_VREPLACE_SUBST = prove
 (`!t m h il i. m < 32 /\ ht_named_permitted (HInst i il)
      ==> ht_vreplace m h il (ht_localize t []) =
          ht_localize (VSUBST il t) []`,
  SIMP_TAC[ht_named_permitted;HT_VREPLACE;HT_SIMAGE]);;
