(* The task is existential and internal. Only a VM success supplies
   the equalities needed to enter the fast checker. *)
needs "../../proof/scale_gate.ml";;

let HT_SCALE_OCCURRENCES = prove
 (`!gs src qs. ht_read_spec gs = SOME(src,qs) ==>
         ht_request_positions gs HAS_SIZE LENGTH qs`,
  REWRITE_TAC[ht_read_spec;HT_BIND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_request_positions;option_INJ;UNWIND_THM1;
                  SET_RULE `({i | i IN s}:num->bool) = s`] THEN
  ASM_MESON_TAC[HT_X_POSITIONS_SIZE]);;

let HT_SCALE_SHARED = prove
 (`!ds src. ht_retains ds src ==> ht_shared src ds = src`,
  REWRITE_TAC[ht_shared;ht_retains] THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM;FILTER] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (h:ht_entry) ds /\ FILTER (\d. EX (ht_overlap d) ds) t = t`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `EX (ht_overlap h) ds` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `h:ht_entry` THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_overlap;ht_schemes;MAP;MEM;EX;FST]);;

let HT_SCALE_OVERLAP = prove
 (`!ds d e. ht_signature ds /\ MEM d ds /\ MEM e ds /\ ht_overlap d e ==> d = e`,
  REWRITE_TAC[ht_overlap;GSYM EX_MEM;MEM_MAP;EXISTS_PAIR_THM;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[HT_SYMBOL_OWNER]; ASM_MESON_TAC[HT_TYPE_OWNER]]);;

let HT_SCALE_ID = prove
 (`!d. ht_retype_entry (\x. x) d = d`,
  SUBGOAL_THEN `!a. ht_retype (\x. x) a = a` ASSUME_TAC THENL
   [MATCH_MP_TAC type_INDUCT THEN ASM_SIMP_TAC[ht_retype];ALL_TAC] THEN
  SUBGOAL_THEN `!t. ht_retype_tm (\x. x) t = t` ASSUME_TAC THENL
   [MATCH_MP_TAC term_INDUCT THEN ASM_SIMP_TAC[ht_retype_tm];ALL_TAC] THEN
  MATCH_MP_TAC ht_entry_INDUCT THEN ASM_REWRITE_TAC[ht_retype_entry;MAP_ID]);;

let HT_SCALE_AGREE = prove
 (`!src ds. ht_signature src /\ ht_signature ds /\ ht_retains ds src ==>
           ht_definitions_agree src ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_definitions_agree;HT_SCALE_SHARED;ht_retains] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `\x:string. x` THEN
  REWRITE_TAC[HT_SCALE_ID] THEN ASM_MESON_TAC[HT_SCALE_OVERLAP;ht_retains]);;

let HT_SCALE_BASIS = prove
 (`!ds plan. ht_signature ds /\ ht_retains ds plan /\
      ALL (\n. MEM n (MAP FST (ht_symbols plan))) ht_axiom_names /\
      ht_standard_meanings plan ==> ht_standard_meanings ds`,
  REWRITE_TAC[ht_standard_meanings;GSYM ALL_MEM;ht_retains;MEM_MAP;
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

let HT_SCALE_DATA = prove
 (`!src qs g plan. ht_scale_guard src qs g plan ==>
    let job = ht_task_make(g,ht_flt_axioms,plan) in
    ht_task_goal job = g /\ ht_task_axioms job = ht_flt_axioms /\
    ht_task_plan job = plan /\ ht_task_policy job = ht_flt_policy`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_scale_guard;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_task_valid(g,ht_flt_axioms,plan)`
   (STRIP_ASSUME_TAC o MATCH_MP HT_TASK_DATA) THENL
   [ASM_REWRITE_TAC[ht_task_valid] THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_flt_axioms;LENGTH;ARITH];
      MP_TAC HT_FLT_AXIOMS THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];
    ASM_REWRITE_TAC[FUN_EQ_THM;ht_task_policy;ht_flt_policy]]);;

let HT_SCALE_GATE = prove
 (`!gs files n. ht_scale_gate gs files = SOME n ==>
    ?src qs g plan.
        ht_read_spec gs = SOME(src,qs) /\ n = LENGTH qs /\
        ht_scale_guard src qs g plan /\
        MAP (\bs. ht_scale_unpack bs 256) files = ht_scale_vectors g plan`,
  REWRITE_TAC[ht_scale_gate;HT_BIND;EXISTS_PAIR_THM;ht_scale_test;
              FST;SND;LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

(* The final result must come from a t in the supplied proof. The
   only other possible origin is the incoming archive, empty here. *)
let HT_FULL_ARCHIVE_SOURCE = prove
 (`!policy line st st' hp.
     ht_full_record policy line st = SOME st' /\ MEM hp (ht_full_archive st')
     ==> MEM hp (ht_full_archive st) \/
         ht_kind line = 3 /\ ht_read_claim (FST(SND(SND st))) line = SOME hp`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record;ht_full_archive;FST;SND] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[MEM;PAIR_EQ;option_INJ]);;

let HT_FOLD_WITNESS = prove
 (`!policy lines st ds hp.
    ht_full_fold policy lines st = SOME(ds,hp)
    ==> MEM hp (ht_full_archive st) \/ ht_has_claim policy lines st hp`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_fold;ht_full_finish;ht_full_archive;
                ht_has_claim;HT_OPTION_GUARD;HT_BIND;ht_lookup;
                option_INJ;PAIR_EQ;EXISTS_PAIR_THM] THEN MESON_TAC[MEM_EL;PAIR_EQ];
    REWRITE_TAC[ht_has_claim;ht_full_fold;HT_BIND] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN
     `u:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    FIRST_X_ASSUM (fun ih -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP ih)) THENL
     [FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
        MP_TAC (MATCH_MP HT_FULL_ARCHIVE_SOURCE (CONJ h k)))) THEN MESON_TAC[];
      ASM_MESON_TAC[]]]);;

let HT_FULL_WITNESS = prove
 (`!policy bs ds hp. ht_full_check policy bs = SOME(ds,hp)
    ==> ?lines. ht_read_lines bs = SOME lines /\ ht_has_claim policy lines ht_full_initial hp`,
  REWRITE_TAC[ht_full_check;HT_BIND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `lines:(num list)list`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP HT_FOLD_WITNESS))) THEN
  ASM_REWRITE_TAC[ht_full_initial;ht_full_archive;MEM] THEN MESON_TAC[]);;

let ht_scale_result = new_definition
 `ht_scale_result gs bs n <=>
    ht_request_positions gs HAS_SIZE n /\
    ?src ds g. ht_same_language gs n src ds /\
       ht_full_check ht_flt_policy bs = SOME(ds,[],g) /\
       (?lines. ht_read_lines bs = SOME lines /\
                ht_has_claim ht_flt_policy lines ht_full_initial ([],g)) /\
       ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
       (!p. ht_nonstandard gs p ==>
            ht_discharge p g /\ ht_in_language (ht_shared src ds) p /\
            ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                        (MAP ht_translate ds) {} (ht_to_view p)) /\
       (!lines k q. ht_read_lines bs = SOME lines /\
                    ht_has_claim ht_flt_policy lines ht_full_initial (k,q) ==>
                    ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                      (MAP ht_translate ds) (IMAGE ht_to_view (set_of_list k)) (ht_to_view q))`;;

let HT_SCALE_INCLUSION = prove
 (`!src qs g plan ds bs. ht_scale_guard src qs g plan /\
      ht_task_check (ht_task_make(g,ht_flt_axioms,plan)) bs = SOME ds ==>
      ht_full_check ht_flt_policy bs = SOME(ds,[],g) /\
      ht_retains ds plan /\ ht_retains ds src`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP HT_SCALE_DATA th)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_scale_guard;GSYM ALL_MEM] th))
    (MP_TAC o MATCH_MP HT_TASK_ACCEPT)) THEN
  ASM_REWRITE_TAC[ht_retains;ht_task_anchors;MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let HT_SCALE_SOUND = prove
 (`!gs bs src qs g plan ds.
    ht_read_spec gs = SOME(src,qs) /\ ht_scale_guard src qs g plan /\
    ht_task_check (ht_task_make(g,ht_flt_axioms,plan)) bs = SOME ds
    ==> ht_scale_result gs bs (LENGTH qs)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    STRIP_ASSUME_TAC (MATCH_MP HT_SCALE_INCLUSION th) THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[ht_scale_guard] (CONJUNCT1 th)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FULL_SOUND) THEN
  SUBGOAL_THEN `ht_signature ds /\ ht_signature src` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_THEORY_SIGNATURE;HT_READ_GOALS_SIGNATURE];ALL_TAC] THEN
  REWRITE_TAC[ht_scale_result] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_SCALE_OCCURRENCES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`;`g:term`] THEN
  ASM_SIMP_TAC[HT_TRANSLATE_THEORY] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ht_same_language;option_INJ;PAIR_EQ;HT_SCALE_AGREE] THEN
    CONJ_TAC THENL [EXISTS_TAC `qs:term list` THEN REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_standard_meanings;GSYM ALL_MEM]) THEN
      REWRITE_TAC[ht_standard_meanings;GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC HT_SCALE_BASIS THEN EXISTS_TAC `plan:ht_entry list` THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[HT_FULL_WITNESS];
    X_GEN_TAC `p:term` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ht_in_language src p /\ ht_discharge p g` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM;HT_NONSTANDARD];ALL_TAC] THEN
    ASM_SIMP_TAC[HT_SCALE_SHARED] THEN MATCH_MP_TAC HT_DISCHARGE THEN
    EXISTS_TAC `g:term` THEN ASM_MESON_TAC[HT_RETAIN_LANGUAGE];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[HT_FULL_EVERY_CLAIM]]);;
