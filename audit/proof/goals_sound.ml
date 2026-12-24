(* Transport derivations to the specification's spelling and numbering.
   Keep the original proof history as well for the per-claim result. *)
needs "../../proof/sheet_transfer.ml";;

let ht_echo_result = new_definition
 `ht_echo_result gs bs n <=>
    ht_request_positions gs HAS_SIZE n /\
    ?src ds lines vs f.
      ht_rebinding ds f /\
      ht_swaps vs 0 = 0 /\
      ht_echo_well_formed bs ds lines /\
      ht_same_language gs n src (MAP (ht_move_entry (REVERSE vs)) (MAP f ds)) /\
      ht_ptheory (IMAGE ht_decode_tm ht_flt_policy)
                 (MAP ht_translate (MAP (ht_move_entry (REVERSE vs)) (MAP f ds))) /\
      (!p. ht_nonstandard gs p ==>
           (?q t. ht_has_claim ht_flt_policy lines ht_full_initial ([],q) /\
                  ACONV q t /\ ht_discharge (ht_move_term vs p) t) /\
           ht_in_language (ht_shared src (MAP (ht_move_entry (REVERSE vs)) (MAP f ds))) p /\
           ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                 (MAP ht_translate (MAP (ht_move_entry (REVERSE vs)) (MAP f ds))) {} (ht_to_view p)) /\
      (!h p. ht_has_claim ht_flt_policy lines ht_full_initial (h,p) ==>
         ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds)
           (IMAGE ht_to_view (set_of_list h)) (ht_to_view p))`;;

let HT_ECHO_RESULT = prove
 (`!gs bs n. ht_echo_result gs bs n ==> ht_requests_proved gs n`,
  REWRITE_TAC[ht_echo_result;ht_requests_proved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
    [`src:ht_entry list`;`MAP (ht_move_entry (REVERSE vs)) (MAP (f:ht_entry->ht_entry) ds)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_INTRO_STANDARD = prove
 (`!ds plan. ht_signature ds /\ ht_retains ds plan /\
      ht_intro_basis plan ds /\
      ht_standard_meanings plan ==> ht_standard_meanings ds`,
  REWRITE_TAC[ht_standard_meanings;ht_intro_basis;GSYM ALL_MEM;ht_retains;MEM_MAP;
              HT_SYMBOLS_MEMBER;EXISTS_PAIR_THM;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:ht_entry` THEN
  DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM (d:ht_entry) plan` ASSUME_TAC THENL
   [FIRST_X_ASSUM (X_CHOOSE_THEN `c:string` (X_CHOOSE_THEN `a:type` STRIP_ASSUME_TAC) o
       REWRITE_RULE[GSYM EX_MEM;EXISTS_PAIR_THM;FST] o
       check (fun th -> is_comb(concl th) && fst(strip_comb(concl th)) = `EX:(string#type->bool)->(string#type)list->bool`)) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `c:string`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_SYMBOL_OWNER];
    FIRST_X_ASSUM (MP_TAC o SPEC `d:ht_entry`) THEN ASM_REWRITE_TAC[]]);;

let ht_echo_guard = new_definition
 `ht_echo_guard gs bs extra qs src plan <=>
    ht_read_spec gs = SOME(src,qs) /\
    ~(ht_echo_edge bs extra = []) /\ HD(ht_echo_edge bs extra) = 10 /\
    ?ys ps vs g rows ns kept.
            ht_lines (ht_sheet I 2 bs) = SOME rows /\ ht_sheet_names rows = SOME ns /\
            kept = FILTER (ht_sheet_has ns) src /\ ht_signature kept /\
            ht_sheet_cover plan ns /\ (!d. ht_binder_match d (g d)) /\
            ht_lines (TL(ht_echo_edge bs extra)) = SOME ys /\
            ht_swaps vs 0 = 0 /\ ht_standard_meanings src /\
            ht_probe_guard ys (MAP g (MAP (ht_move_entry vs) kept)) ht_echo_goal plan /\
            ht_echo_rows ys (MAP (ht_move_entry vs) kept) [] [] F = SOME ps /\
            ALL (\p. ht_in_language kept p /\
                     ht_in_language (MAP g (MAP (ht_move_entry vs) kept)) (ht_move_term vs p) /\
                     EX (ht_discharge (ht_move_term vs p)) ps) qs`;;

let HT_ECHO_GATE = prove
 (`!gs bs extra files n.
    ht_sheet_gate gs (CONS (ht_echo_edge bs extra) (CONS (ht_sheet I 2 bs) files)) = SOME n ==>
    ?src qs plan. n = LENGTH qs /\ ht_echo_guard gs bs extra qs src plan /\
                  MAP (\bs. ht_scale_unpack bs 256) files = ht_scale_vectors ht_echo_goal plan`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sheet_gate;LET_DEF;LET_END_DEF;HT_BIND;EXISTS_PAIR_THM;NOT_CONS_NIL;HD;TL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;FST;SND;ht_sheet_test;
       LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:(num list)list` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `rows:(num list)list` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ns:string list#string list` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `ps:term list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`qs:term list`] THEN
  FIRST_ASSUM (fun th -> if mem (fst(strip_comb(concl th))) [`ht_scale_guard`;`ht_probe_guard`]
    then EXISTS_TAC (rand(concl th)) else failwith "guard") THEN
  REWRITE_TAC[ht_echo_guard] THEN REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN TRY (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (MAP_EVERY EXISTS_TAC [`ys:(num list)list`;`ps:term list`;`ht_goals_swaps ys`] THEN
       FIRST_ASSUM (fun th -> match strip_comb(concl th) with
         | h,[_;src;_;_] when h = `ht_probe_guard` -> EXISTS_TAC (rand(rator src))
         | _ -> failwith "guard") THEN
       MAP_EVERY EXISTS_TAC [`rows:(num list)list`;`ns:string list#string list`;
          `FILTER (ht_sheet_has ns) src`] THEN
       REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[HT_SPELL]) THEN
  UNDISCH_TAC `~(ht_echo_edge bs extra = [] \/ ~(HD(ht_echo_edge bs extra) = 10))` THEN
  CONV_TAC TAUT);;

let HT_ECHO_SOUND = prove
 (`!gs bs extra src qs plan ds.
    ht_echo_guard gs bs extra qs src plan /\
    ht_task_check (ht_task_make(ht_echo_goal,ht_flt_axioms,plan)) (APPEND bs extra) = SOME ds
    ==> ht_echo_result gs bs (LENGTH qs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_guard] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      STRIP_ASSUME_TAC(MATCH_MP HT_PROBE_CHECK (CONJ h i)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FULL_SOUND) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I [HT_BIND] o
    GEN_REWRITE_RULE LAND_CONV [ht_full_check]) THEN
  SUBGOAL_THEN `?lines. ht_read_lines bs = SOME lines /\ x = APPEND lines ys`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ECHO_FRAME THEN EXISTS_TAC `extra:num list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `x = APPEND (lines:(num list)list) ys`) THEN
  UNDISCH_THEN `kept = FILTER (ht_sheet_has ns) src` (ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `!d. MEM d ds ==> ht_sheet_seen ns d` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SHEET_ALL THEN MAP_EVERY EXISTS_TAC
      [`lines:(num list)list`;`ht_flt_policy`;`ys:(num list)list`;`bs:num list`;
       `[]:term list,ht_echo_goal`;`rows:(num list)list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ECHO_TAGS];ALL_TAC] THEN
  ABBREV_TAC `moved = MAP (ht_move_entry vs) kept` THEN
  SUBGOAL_THEN `ht_echo_rows ys (MAP (g:ht_entry->ht_entry) moved) [] [] F = SOME ps` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_SPELL_ROWS]; ALL_TAC] THEN
  SUBGOAL_THEN `ht_retains ds plan /\ ht_retains ds (MAP (g:ht_entry->ht_entry) moved)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PROBE_INCLUSION THEN
    MAP_EVERY EXISTS_TAC [`ys:(num list)list`;`ht_echo_goal`;`lines:(num list)list`;
      `ht_flt_policy`;`ht_full_initial`;`[]:term list,ht_echo_goal`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ECHO_TAGS];ALL_TAC] THEN
  MP_TAC(SPECL [`lines:(num list)list`;`MAP (g:ht_entry->ht_entry) moved:ht_entry list`;`ds:ht_entry list`;
                `ys:(num list)list`;`ps:term list`;`[]:term list,ht_echo_goal`;`bs:num list`] HT_ECHO_HITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_intro_basis plan ds` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SHEET_BASIS THEN EXISTS_TAC `ns:string list#string list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_standard_meanings ds` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_INTRO_STANDARD THEN EXISTS_TAC `plan:ht_entry list` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_probe_guard]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`gs:num list`;`src:ht_entry list`;`qs:term list`;`ds:ht_entry list`;
                `vs:(num#num)list`;`g:ht_entry->ht_entry`;`ns:string list#string list`;
                `kept:ht_entry list`] HT_SHEET_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:ht_entry->ht_entry` STRIP_ASSUME_TAC) THEN REWRITE_TAC[ht_echo_result] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_SCALE_OCCURRENCES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`;`lines:(num list)list`;
                       `vs:(num#num)list`;`f:ht_entry->ht_entry`] THEN
  ASM_SIMP_TAC[HT_MOVE_THEORY] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:term` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ht_in_language kept p /\ ht_in_language (MAP (g:ht_entry->ht_entry) moved) (ht_move_term vs p) /\
                  EX (ht_discharge (ht_move_term vs p)) ps` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM;HT_NONSTANDARD];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GSYM EX_MEM]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC HT_MOVE_PROOF THEN EXISTS_TAC `kept:ht_entry list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_ECHO_DISCHARGE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_RETAIN_LANGUAGE;HT_REBIND_PROOF];
    ASM_MESON_TAC[HT_XPROOF_PLAIN]]);;
