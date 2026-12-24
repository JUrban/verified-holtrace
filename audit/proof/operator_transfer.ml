(* Connect the executable operation on stamps to renaming in the
   direct calculus. Reverse the swaps to recover the original numbers. *)
needs "../../proof/operator_plain.ml";;

let HT_MOVE_APPEND = prove
 (`!vs ws x:num. ht_swaps (APPEND vs ws) x = ht_swaps ws (ht_swaps vs x)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_swaps;APPEND]);;

let HT_MOVE_REVERSE = prove
 (`!vs x:num. ht_swaps (REVERSE vs) (ht_swaps vs x) = x`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_swaps;REVERSE;HT_MOVE_APPEND] THEN
  GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

let HT_MOVE_PERM = prove
 (`!vs. ht_swaps vs 0 = 0 ==>
     ht_op_perm (ht_swaps vs) /\ ht_op_perm (ht_swaps (REVERSE vs))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_op_perm;HT_SWAPS_INJ] THEN
  MP_TAC (SPEC `vs:(num#num)list` HT_MOVE_REVERSE) THEN
  MP_TAC (SPEC `REVERSE(vs:(num#num)list)` HT_MOVE_REVERSE) THEN
  REWRITE_TAC[REVERSE_REVERSE] THEN ASM_MESON_TAC[]);;

let HT_MOVE_STAMP = prove
 (`!vs i. ht_swaps (MAP (\p. ht_stamp (FST p),ht_stamp (SND p)) vs) (ht_stamp i) =
         ht_stamp (ht_swaps vs i)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_swaps;MAP;FST;SND;HT_STAMP_INJ] THEN
  GEN_TAC THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;

let HT_MOVE_TYPE = prove
 (`!vs.
     (!t. ht_move_type vs (ht_encode_type t) =
          ht_encode_type (ht_op_type (ht_swaps vs) t)) /\
     (!ts. ht_move_type vs (ht_tyargs (ht_encode_types ts)) =
           ht_tyargs (ht_encode_types (ht_op_types (ht_swaps vs) ts)))`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_op_type;ht_encode_type;ht_tyapp;ht_tyargs;ht_move_type;
              HT_ENCODE_NO_MARKER;domain;codomain;HT_MOVE_STAMP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC (SPEC `a0:num` num_CASES) THEN
  ASM_REWRITE_TAC[ht_stamp;type_DISTINCT;codomain]);;

let HT_MOVE_TERM = prove
 (`!vs t. ht_move_term vs (ht_encode_tm t) =
       ht_encode_tm (ht_op_term (ht_swaps vs) t)`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_op_term;ht_encode_tm;ht_move_term;HT_MOVE_TYPE]);;

let HT_MOVE_DECODE = prove
 (`!vs ds t. ht_in_language ds t ==>
    ht_decode_tm (ht_move_term vs t) = ht_op_term (ht_swaps vs) (ht_decode_tm t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_ENCODE_TM) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[HT_MOVE_TERM;HT_DECODE_TM]);;

let HT_MOVE_RETURN = prove
 (`!vs ds t. ht_in_language ds t ==>
    ht_move_term (REVERSE vs) (ht_move_term vs t) = t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  SUBGOAL_THEN `!ty. ht_type_ok (ht_arity ds) ty ==>
    ht_move_type (REVERSE vs) (ht_move_type vs ty) = ty` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN (X_CHOOSE_THEN `a:ht_plain_type` (SUBST1_TAC o SYM o CONJUNCT2) o
      MATCH_MP HT_ENCODE_RANGE) THEN
    REWRITE_TAC[HT_MOVE_TYPE;CONJUNCT1 (MATCH_MP
      (SPECL [`ht_swaps(vs:(num#num)list)`;`ht_swaps(REVERSE(vs:(num#num)list))`] HT_OP_INVERSE)
      (SPEC `vs:(num#num)list` HT_MOVE_REVERSE))];
    REWRITE_TAC[ht_in_language;ht_move_term;term_INJ] THEN ASM_MESON_TAC[]]);;

let HT_MOVE_TM_INVERSE = prove
 (`!vs t. ht_op_term (ht_swaps (REVERSE vs)) (ht_op_term (ht_swaps vs) t) = t`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_op_term;CONJUNCT1 (MATCH_MP
    (SPECL [`ht_swaps(vs:(num#num)list)`;`ht_swaps(REVERSE(vs:(num#num)list))`] HT_OP_INVERSE)
    (SPEC `vs:(num#num)list` HT_MOVE_REVERSE))]);;

let HT_MOVE_TYPEOF = prove
 (`!vs ds t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t ==>
    typeof (ht_move_term vs t) = ht_encode_type (ht_op_type (ht_swaps vs) (ht_decode_type (typeof t)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let typed = CONJUNCT2 (REWRITE_RULE[ht_plain_good] (MATCH_MP HT_LIFT_TERM th)) in
    let eq = MATCH_MP HT_ENCODE_TM (CONJUNCT1(CONJUNCT2 th)) in
    MP_TAC (MATCH_MP HT_ENCODE_HAS_TYPE
       (MATCH_MP (SPEC `ht_swaps(vs:(num#num)list)` HT_OP_HAS_TYPE) typed)) THEN
    REWRITE_TAC[GSYM HT_HAS_TYPE;GSYM HT_MOVE_TERM;eq]) THEN MESON_TAC[]);;

let HT_MOVE_DECLARE = prove
 (`!vs ds d. ht_signature ds /\ ht_can_declare ds d ==>
    ht_translate (ht_move_entry vs d) = ht_op_entry (ht_swaps vs) (ht_translate d) /\
    ht_move_entry (REVERSE vs) (ht_move_entry vs d) = d`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_translate;ht_op_entry;ht_move_entry;HT_MOVE_REVERSE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let at rule = SPECL [`vs:(num#num)list`;`ds:ht_entry list`] rule in
  ASM_SIMP_TAC[at HT_MOVE_DECODE;at HT_MOVE_TYPEOF;at HT_MOVE_RETURN;HT_DECODE_ENCODE] THEN
  MP_TAC (SPECL [`ht_arity ds`;`typeof a5`] HT_TRANSLATE_PREDICATE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ht_op_type;ht_encode_type;domain;HT_DECODE_ENCODE]);;

let HT_MOVE_SIGNATURE = prove
 (`!vs ds. ht_signature ds ==>
    MAP ht_translate (MAP (ht_move_entry vs) ds) =
      MAP (ht_op_entry (ht_swaps vs)) (MAP ht_translate ds) /\
    (!d. MEM d ds ==> ht_move_entry (REVERSE vs) (ht_move_entry vs d) = d)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ht_signature;MEM;CONS_11] THEN
  ASM_MESON_TAC[HT_MOVE_DECLARE]);;

let HT_MOVE_INDIVIDUAL = prove
 (`!vs. ht_swaps vs 0 = 0 ==> ht_move_type vs (ht_tyapp 0 []) = ht_tyapp 0 []`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPEC `HAppT 0 []` (CONJUNCT1(SPEC `vs:(num#num)list` HT_MOVE_TYPE))) THEN
  ASM_REWRITE_TAC[ht_op_type;ht_encode_type]);;

let HT_MOVE_POLICY = prove
 (`!vs. ht_swaps vs 0 = 0 ==>
     (!p. (IMAGE ht_decode_tm ht_flt_policy) p ==>
          (IMAGE ht_decode_tm ht_flt_policy) (ht_op_term (ht_swaps vs) p))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [GSYM IN] THEN REWRITE_TAC[IN_IMAGE] THEN REWRITE_TAC[IN;ht_flt_policy] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:term` STRIP_ASSUME_TAC) THEN EXISTS_TAC `t:term` THEN
  SUBGOAL_THEN `ht_in_language ht_axiom_basis t` ASSUME_TAC THENL
   [MP_TAC HT_AXIOM_BASIS THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_move_term vs t = t` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM t ht_flt_axioms` THEN REWRITE_TAC[ht_flt_axioms;MEM] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[ht_move_term;HT_MOVE_INDIVIDUAL;ht_move_type;type_DISTINCT;ht_tyapp;ht_tyargs;
                 ht_stamp;domain;codomain;HT_MOVE_STAMP];
    ASM_SIMP_TAC[GSYM (SPECL [`vs:(num#num)list`;`ht_axiom_basis`] HT_MOVE_DECODE)]]);;

let HT_MOVE_BASIS = prove
 (`!vs n t. MEM (HDefine n t) ht_axiom_basis ==> ht_move_term vs t = t`,
  let basis = ht_language_compute [ht_axiom_basis;ht_axiom_names;ht_flt_plan] `ht_axiom_basis` in
  REPEAT GEN_TAC THEN REWRITE_TAC[basis;MEM;injectivity "ht_entry"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_move_term;ht_move_type;type_DISTINCT]);;

let HT_MOVE_ALPHA = prove
 (`!vs. ht_swaps vs 0 = 0 ==> !ds es s t.
    ht_in_language ds s /\ ht_in_language es t /\ ACONV s t ==>
    ACONV (ht_move_term vs s) (ht_move_term vs t)`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_MOVE_PERM) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let s = SYM (MATCH_MP HT_ENCODE_TM (CONJUNCT1 th))
    and t = SYM (MATCH_MP HT_ENCODE_TM (CONJUNCT1(CONJUNCT2 th))) in
    MP_TAC (CONJUNCT2(CONJUNCT2 th)) THEN
    ONCE_REWRITE_TAC[s;t]) THEN
  ASM_SIMP_TAC[HT_PLAIN_ALPHA;HT_MOVE_TERM;GSYM HT_OP_VIEW]);;

let HT_MOVE_BODY = prove
 (`!ds n t. ht_signature ds /\ MEM (HDefine n t) ds ==> ht_in_language ds t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    (MATCH_MP HT_RETAIN_LANGUAGE (SPECL [`t:ht_entry list`;`h:ht_entry`] HT_RETAINS_STEP)) THEN
  ASM_MESON_TAC[ht_can_declare]);;

let HT_MOVE_KEY = prove
 (`!vs d. MAP FST (ht_schemes (ht_move_entry vs d)) = MAP FST (ht_schemes d) /\
          MAP FST (ht_tyops (ht_move_entry vs d)) = MAP FST (ht_tyops d)`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_move_entry;ht_schemes;ht_tyops;MAP;FST]);;

let HT_MOVE_STANDARD = prove
 (`!vs ds. ht_swaps vs 0 = 0 /\ ht_signature ds /\ ht_standard_meanings ds ==>
      ht_standard_meanings (MAP (ht_move_entry vs) ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_standard_meanings;GSYM ALL_MEM;MEM_MAP] THEN
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `d:ht_entry` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `?n ty. MEM (n,ty) (ht_schemes d) /\ MEM n ht_axiom_names`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?n. MEM n (MAP FST (ht_schemes (ht_move_entry vs d))) /\
                      MEM n ht_axiom_names` MP_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[GSYM EX_MEM]) THEN REWRITE_TAC[MEM_MAP] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[HT_MOVE_KEY] THEN REWRITE_TAC[MEM_MAP;EXISTS_PAIR_THM;FST] THEN MESON_TAC[]];ALL_TAC] THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`d:ht_entry`;`n:string`;`ty:type`] HT_STANDARD_MEANINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ACONV (ht_move_term vs t) u` MP_TAC THENL
   [MP_TAC (SPECL [`ds:ht_entry list`;`ht_axiom_basis`;`t:term`;`u:term`]
        (MATCH_MP HT_MOVE_ALPHA (ASSUME `ht_swaps vs 0 = 0`))) THEN
    ASM_SIMP_TAC[SPECL [`vs:(num#num)list`;`n:string`] HT_MOVE_BASIS] THEN
    MP_TAC HT_AXIOM_BASIS THEN ASM_MESON_TAC[HT_MOVE_BODY];
    ASM_REWRITE_TAC[ht_move_entry;ht_axiom_key;option_DISTINCT;GSYM HT_LOCAL_ACONV;GSYM EX_MEM] THEN
    DISCH_TAC THEN EXISTS_TAC `HDefine n u` THEN ASM_REWRITE_TAC[ht_axiom_key]]);;

let HT_MOVE_OVERLAP = prove
 (`!vs ws d e. ht_overlap (ht_move_entry vs d) (ht_move_entry ws e) <=> ht_overlap d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_overlap;HT_MOVE_KEY] THEN
  STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_move_entry;ht_schemes;ht_tyops;EX;FST]);;

let HT_MOVE_AGREE = prove
 (`!vs ds src. ht_signature ds /\ ht_signature src /\
     ht_retains ds (MAP (ht_move_entry vs) src) ==>
     ht_retains (MAP (ht_move_entry (REVERSE vs)) ds) src /\
     ht_definitions_agree src (MAP (ht_move_entry (REVERSE vs)) ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. MEM d src ==> MEM (ht_move_entry vs d) ds /\
       ht_move_entry (REVERSE vs) (ht_move_entry vs d) = d` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_retains;MEM_MAP]) THEN ASM_MESON_TAC[HT_MOVE_SIGNATURE];ALL_TAC] THEN
  SUBGOAL_THEN `ht_retains (MAP (ht_move_entry (REVERSE vs)) ds) src` ASSUME_TAC THENL
   [REWRITE_TAC[ht_retains;MEM_MAP] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[ht_definitions_agree;HT_SCALE_SHARED;ht_retains] THEN
  REWRITE_TAC[MEM_MAP] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:ht_entry` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `\x:string. x` THEN REWRITE_TAC[HT_SCALE_ID] THEN
  SUBGOAL_THEN `ht_overlap (ht_move_entry vs d) u` MP_TAC THENL
   [MP_TAC (SPECL [`REVERSE(vs:(num#num)list)`;`REVERSE(vs:(num#num)list)`;
                   `ht_move_entry vs d`;`u:ht_entry`] HT_MOVE_OVERLAP) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM (MP_TAC o SPEC `d:ht_entry` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SCALE_OVERLAP]]);;

let ht_move_transfer rule =
  let perm = ASSUME `ht_op_perm (ht_swaps (REVERSE(vs:(num#num)list)))` in
  let zero = CONJUNCT1 (REWRITE_RULE[ht_op_perm] perm) in
  MP (SPECL [`ht_swaps (REVERSE(vs:(num#num)list))`;`IMAGE ht_decode_tm ht_flt_policy`] rule)
     (CONJ perm (MATCH_MP HT_MOVE_POLICY zero));;

let HT_MOVE_THEORY = prove
 (`!vs ds. ht_swaps vs 0 = 0 /\ ht_theory ht_flt_policy ds ==>
     ht_ptheory (IMAGE ht_decode_tm ht_flt_policy)
       (MAP ht_translate (MAP (ht_move_entry (REVERSE vs)) ds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_MOVE_PERM) THEN
  ASM_SIMP_TAC[HT_MOVE_SIGNATURE] THEN
  MATCH_MP_TAC (ht_move_transfer HT_OP_THEORY) THEN
  ASM_SIMP_TAC[HT_TRANSLATE_THEORY]);;

let HT_MOVE_PROOF = prove
 (`!vs ds src p. ht_swaps vs 0 = 0 /\ ht_signature ds /\ ht_in_language src p /\
     ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
         (MAP ht_translate ds) {} (ht_to_view (ht_move_term vs p)) ==>
     ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
         (MAP ht_translate (MAP (ht_move_entry (REVERSE vs)) ds)) {} (ht_to_view p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_MOVE_PERM) THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP (ht_move_transfer HT_OP_DERIVES)) THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES;HT_MOVE_SIGNATURE;ht_to_view;HT_OP_VIEW;
     SPECL [`vs:(num#num)list`;`src:ht_entry list`] HT_MOVE_DECODE;HT_MOVE_TM_INVERSE]);;

let HT_MOVE_LANGUAGE = prove
 (`!gs src qs ds vs. ht_read_spec gs = SOME(src,qs) /\
     ht_swaps vs 0 = 0 /\ ht_standard_meanings src /\ ht_standard_meanings ds /\
     ht_signature ds /\ ht_retains ds (MAP (ht_move_entry vs) src)
     ==> ht_same_language gs (LENGTH qs) src (MAP (ht_move_entry (REVERSE vs)) ds) /\
         ht_shared src (MAP (ht_move_entry (REVERSE vs)) ds) = src`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_READ_GOALS_SIGNATURE) THEN
  MP_TAC (SPECL [`vs:(num#num)list`;`ds:ht_entry list`;`src:ht_entry list`] HT_MOVE_AGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_op_perm] o
    CONJUNCT2 o MATCH_MP HT_MOVE_PERM) THEN
  ASM_SIMP_TAC[ht_same_language;HT_SCALE_SHARED;HT_MOVE_STANDARD;option_INJ;PAIR_EQ] THEN
  EXISTS_TAC `qs:term list` THEN REWRITE_TAC[]);;
