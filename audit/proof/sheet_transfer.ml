(* Transport only the declarations that the proof shares. Coverage
   survives binder changes and the permutation of operator numbers.
   Sharing is computed again on the final theory in the conclusion. *)
needs "../../proof/binder_stream.ml";;
needs "../../proof/sheet_rows.ml";;

let HT_SHEET_BASIS = prove
 (`!ds plan ns. (!d. MEM d ds ==> ht_sheet_seen ns d) /\ ht_sheet_cover plan ns
    ==> ht_intro_basis plan ds`,
  REWRITE_TAC[ht_sheet_seen;ht_sheet_cover;ht_intro_basis;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:string` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (c:string) (FST(ns:string list#string list))` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM (c:string) (MAP FST (ht_symbols ds))` THEN
    REWRITE_TAC[MEM_MAP;HT_SYMBOLS_MEMBER] THEN STRIP_TAC THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> MP_TAC (CONJUNCT1(MATCH_MP h i)))) THEN
    REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_SHEET_OVERLAP = prove
 (`!ns d e. ht_sheet_seen ns e /\ ht_overlap d e ==> ht_sheet_has ns d`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_sheet_seen;ht_overlap;ht_sheet_has;ht_tyops;ht_schemes;EX;FST] THEN
  MESON_TAC[]);;

let HT_SHEET_REBOUND = prove
 (`!ns ds f vs. (!d. MEM d ds ==> ht_sheet_seen ns d) /\ ht_rebinding ds f ==>
    !e. MEM e (MAP (ht_move_entry vs) (MAP f ds)) ==> ht_sheet_seen ns e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_rebinding;MEM_MAP] THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:ht_entry` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `y:ht_entry` STRIP_ASSUME_TAC) SUBST1_TAC)) THEN
  SUBGOAL_THEN `ht_binder_match y (f y) /\ ht_sheet_seen ns y` MP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
    ASM_REWRITE_TAC[ht_sheet_seen;HT_MOVE_KEY;MATCH_MP HT_BINDER_DOMAINS (CONJUNCT1 th)]));;

let HT_SHEET_SHARED = prove
 (`!ns ds src. (!d. MEM d ds ==> ht_sheet_seen ns d) /\
      ht_retains ds (FILTER (ht_sheet_has ns) src) ==>
    ht_shared src ds = FILTER (ht_sheet_has ns) src`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP HT_SCALE_SHARED th)]) THEN
  REWRITE_TAC[ht_shared] THEN
  SPEC_TAC (`src:ht_entry list`,`src:ht_entry list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `ht_sheet_has ns h` THEN ASM_REWRITE_TAC[FILTER] THEN
  SUBGOAL_THEN `~EX (ht_overlap h) ds` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN ASM_MESON_TAC[HT_SHEET_OVERLAP]);;

let HT_SHEET_AGREE = prove
 (`!ns ds src. (!d. MEM d ds ==> ht_sheet_seen ns d) /\
      ht_retains ds (FILTER (ht_sheet_has ns) src) /\
      ht_definitions_agree (FILTER (ht_sheet_has ns) src) ds ==>
    ht_definitions_agree src ds /\ ht_shared src ds = FILTER (ht_sheet_has ns) src`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_shared src ds = FILTER (ht_sheet_has ns) src` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SHEET_SHARED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_definitions_agree]) THEN
  ASM_SIMP_TAC[HT_SCALE_SHARED;ht_definitions_agree;ht_retains;MEM_FILTER] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SHEET_OVERLAP]);;

let HT_SHEET_TRANSPORT = prove
 (`!gs src qs ds vs g ns kept.
      kept = FILTER (ht_sheet_has ns) src /\ ht_signature kept /\
      (!d. MEM d ds ==> ht_sheet_seen ns d) /\
      ht_read_spec gs = SOME(src,qs) /\
      ht_swaps vs 0 = 0 /\ ht_standard_meanings src /\ ht_standard_meanings ds /\
      ht_theory ht_flt_policy ds /\ (!d. ht_binder_match d (g d)) /\
      ht_retains ds (MAP g (MAP (ht_move_entry vs) kept)) ==>
    ?f. ht_rebinding ds f /\ ht_signature (MAP (f:ht_entry->ht_entry) ds) /\
        ht_theory ht_flt_policy (MAP (f:ht_entry->ht_entry) ds) /\ ht_in_language (MAP (f:ht_entry->ht_entry) ds) = ht_in_language ds /\
        ht_same_language gs (LENGTH qs) src (MAP (ht_move_entry (REVERSE vs)) (MAP (f:ht_entry->ht_entry) ds)) /\
        ht_shared src (MAP (ht_move_entry (REVERSE vs)) (MAP (f:ht_entry->ht_entry) ds)) = kept`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_THEN `kept = FILTER (ht_sheet_has ns) src` SUBST_ALL_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_READ_GOALS_SIGNATURE) THEN
  MP_TAC (SPECL [`FILTER (ht_sheet_has ns) src`;`ds:ht_entry list`;`g:ht_entry->ht_entry`;
                 `vs:(num#num)list`] HT_BINDER_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:ht_entry->ht_entry` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:ht_entry->ht_entry` THEN
  MP_TAC (SPECL [`f:ht_entry->ht_entry`;`ds:ht_entry list`] HT_BINDER_SIGNATURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_REBIND_THEORY;HT_BINDER_CONTEXT] THEN
  MP_TAC (SPECL [`vs:(num#num)list`;`MAP (f:ht_entry->ht_entry) ds`;
    `FILTER (ht_sheet_has ns) src`] HT_MOVE_AGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_definitions_agree src (MAP (ht_move_entry (REVERSE vs)) (MAP (f:ht_entry->ht_entry) ds)) /\
    ht_shared src (MAP (ht_move_entry (REVERSE vs)) (MAP (f:ht_entry->ht_entry) ds)) = FILTER (ht_sheet_has ns) src`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SHEET_AGREE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SHEET_REBOUND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_op_perm] o
    CONJUNCT2 o MATCH_MP HT_MOVE_PERM) THEN
  ASM_SIMP_TAC[ht_same_language;HT_MOVE_STANDARD;HT_BINDER_STANDARD;option_INJ;PAIR_EQ] THEN
  EXISTS_TAC `qs:term list` THEN REWRITE_TAC[]);;
