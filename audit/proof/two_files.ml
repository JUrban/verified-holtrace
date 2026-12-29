(* The complete inputs are lists of octets. No external goal, policy,
   renumbering, declaration list or proof suffix is an argument. *)
needs "../proof/request_reader.ml";;
needs "../proof/request_match.ml";;

let ht_confirm = new_definition
 `ht_confirm src qs ds ps <=>
    ht_standard_meanings src /\ ht_standard_meanings ds /\
    ht_compare_names src ds /\ ht_answers src ds ps qs`;;

let ht_check_requests = new_definition
 `ht_check_requests gs files =
    ht_bind (ht_read_spec gs) (\g.
    ht_bind (ht_file_series (FST g) files [] []) (\r.
      if ht_confirm (FST g) (SND g) (FST r) (SND r)
      then SOME(LENGTH(SND g)) else NONE))`;;

let ht_check_goals = new_definition
 `ht_check_goals gs bs = ht_check_requests gs [bs]`;;

(* State the request predicate independently of the collection pass.
   88 is the X byte. Interpret its reference at that position. *)
let ht_nonstandard = new_definition
 `ht_nonstandard gs p <=>
    ~ht_flt_policy p /\
    ?pre args rest st.
      ht_read_lines gs = SOME(APPEND pre (CONS (CONS 88 args) rest)) /\
      ht_spec_prefix pre ht_full_initial = SOME st /\
      ht_full_axiom (FST(SND(SND st))) args = SOME p`;;

let HT_NONSTANDARD = prove
 (`!gs src qs p. ht_read_spec gs = SOME(src,qs) /\ ht_nonstandard gs p ==> MEM p qs`,
  REWRITE_TAC[ht_nonstandard] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gs:num list`;`src:ht_entry list`;`qs:term list`;
                `pre:(num list)list`;`args:num list`;`rest:(num list)list`] HT_READ_GOALS_X) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[option_INJ]);;

let HT_ASK_MEM = prove
 (`!line st st' xs p. ht_spec_step line st = SOME st' /\
      ht_ask line st = SOME xs /\ MEM p xs ==>
      ?args. line = CONS 88 args /\
             ht_full_axiom (FST(SND(SND st))) args = SOME p /\ ~ht_flt_policy p`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `line:num list` list_CASES) THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_step;ht_file_record;ht_before_record;
                ht_full_record;option_DISTINCT];
    REWRITE_TAC[ht_ask;HD;TL;CONS_11] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_INJ;HT_BIND] THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `ht_flt_policy (x:term)` THEN
      UNDISCH_TAC `MEM (p:term) xs` THEN
      FIRST_ASSUM (SUBST_ALL_TAC o SYM o check (fun th -> rhs(concl th) = `xs:term list`)) THEN
      ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[];
      MESON_TAC[MEM]]]);;

let HT_SPEC_OCCURRENCE = prove
 (`!lines st src qs p.
    ht_spec_fold lines st = SOME(src,qs) /\ MEM p qs ==>
    ~ht_flt_policy p /\
    ?pre args rest s.
      lines = APPEND pre (CONS (CONS 88 args) rest) /\
      ht_spec_prefix pre st = SOME s /\
      ht_full_axiom (FST(SND(SND s))) args = SOME p`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_spec_fold;ht_spec_end;
                HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN MESON_TAC[MEM];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o MATCH_MP HT_COLLECT_STEP) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM_APPEND] THEN DISCH_THEN DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `?args. h = CONS 88 args /\
          ht_full_axiom (FST(SND(SND (st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request)))) args = SOME p /\ ~ht_flt_policy p`
       STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_ASK_MEM]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `[]:(num list)list` THEN
      REWRITE_TAC[APPEND;ht_spec_prefix] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM (MP_TAC o SPECL
       [`st':ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;
        `src:ht_entry list`;`ys:term list`;`p:term`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `CONS (h:num list) pre` THEN
      ASM_REWRITE_TAC[APPEND;ht_spec_prefix;ht_bind] THEN ASM_MESON_TAC[]]]);;

let HT_SPEC_MEM = prove
 (`!gs src qs. ht_read_spec gs = SOME(src,qs) ==>
    !p. MEM p qs <=> ht_nonstandard gs p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN EQ_TAC THENL
   [UNDISCH_TAC `ht_read_spec gs = SOME(src,qs)` THEN
    REWRITE_TAC[ht_read_spec;HT_BIND;ht_nonstandard] THEN
    ASM_MESON_TAC[HT_SPEC_OCCURRENCE];
    ASM_MESON_TAC[HT_NONSTANDARD]]);;

let ht_same_language = new_definition
 `ht_same_language gs n src ds <=>
    (?qs. ht_read_spec gs = SOME(src,qs) /\ LENGTH qs = n) /\
    ht_signature src /\ ht_standard_meanings src /\ ht_standard_meanings ds /\
    ht_definitions_agree src ds`;;

let HT_CONFIRM = prove
 (`!gs src qs ds ps.
    ht_read_spec gs = SOME(src,qs) /\ ht_cut_context ht_flt_policy ds ps /\
    ht_confirm src qs ds ps ==>
    ht_same_language gs (LENGTH qs) src ds /\
    ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
    (!p. ht_nonstandard gs p ==>
         ht_in_language (ht_shared src ds) p /\
         ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) {} (ht_to_view p))`,
  REWRITE_TAC[ht_confirm] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ht_same_language;HT_COMPARE_NAMES] THEN
    ASM_MESON_TAC[HT_READ_GOALS_SIGNATURE];
    ASM_MESON_TAC[HT_TRANSLATE_THEORY;ht_cut_context];
    FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP HT_ANSWERS
       (CONJ (ASSUME `ht_cut_context ht_flt_policy ds ps`) th))) THEN
    ASM_MESON_TAC[HT_NONSTANDARD]]);;

let HT_CHECK_REQUESTS = prove
 (`!gs files n. ht_check_requests gs files = SOME n ==>
    ?src ds. ht_same_language gs n src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_nonstandard gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`,
  REWRITE_TAC[ht_check_requests;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  SUBGOAL_THEN `ht_cut_context ht_flt_policy [] []` ASSUME_TAC THENL
   [REWRITE_TAC[ht_cut_context;ht_theory;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ds:ht_entry list` (X_CHOOSE_THEN `ps:term list` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`] THEN
  SUBST1_TAC (SYM (ASSUME `LENGTH (qs:term list) = n`)) THEN
  MATCH_MP_TAC HT_CONFIRM THEN EXISTS_TAC `ps:term list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_FILE_SERIES]);;

let HT_CHECK_GOALS = prove
 (`!gs bs n. ht_check_goals gs bs = SOME n ==>
    ?src ds. ht_same_language gs n src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_nonstandard gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`,
  REWRITE_TAC[ht_check_goals] THEN MESON_TAC[HT_CHECK_REQUESTS]);;
