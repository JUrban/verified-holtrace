(* Which claims did the files actually make? Read a t record against
   the term table at its position. Preserve *all* claims, even with no
   requests, and trace every answer back to a hypothesis-free t. *)
needs "../proof/two_files.ml";;
needs "../proof/goals.ml";;

let ht_at_claim = new_definition
 `ht_at_claim line
    (st:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request) hp <=>
    ht_kind line = 3 /\ ht_read_claim (FST(SND(SND st))) line = SOME hp`;;

let ht_recorded = new_recursive_definition list_RECURSION
 `(ht_recorded src base grant [] st hp <=> F) /\
  (ht_recorded src base grant (CONS line lines) st hp <=>
     ht_at_claim line st hp \/
     ?s. ht_cut_record (ht_file_key src base (FST st)) grant line (ht_before_record line st) = SOME s /\
         ht_recorded src base grant lines s hp)`;;

let HT_ARCHIVE_RECORD = prove
 (`!ids grant line st s hp.
    ht_cut_record ids grant line (ht_before_record line st) = SOME s ==>
    (MEM hp (ht_full_archive s) <=>
     MEM hp (ht_full_archive st) \/ ht_at_claim line st hp)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_cut_record;ht_before_record;ht_full_archive;
              ht_at_claim;FST;SND] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `ht_kind line = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ht_kind;ARITH];ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_full_install;HT_BIND;HT_OPTION_GUARD;LET_DEF;LET_END_DEF;
                    option_INJ;PAIR_EQ;ARITH] THEN MESON_TAC[];
    ASM_CASES_TAC `ht_kind line = 3` THEN
    ASM_REWRITE_TAC[ht_full_record;ht_full_install;ARITH] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;option_DISTINCT;
                PAIR_EQ;FST;SND] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[MEM;option_INJ;PAIR_EQ] THEN MESON_TAC[]]);;

let HT_RECORDED_FILE = prove
 (`!src base grant lines st ds ps.
    ht_full_live grant st /\ ht_file_pass src base grant lines st = SOME(ds,ps) ==>
    (!h p. MEM (h,p) (ht_full_archive st) \/ ht_recorded src base grant lines st (h,p)
           ==> ht_xproof grant ds h p) /\
    (!q. MEM q ps ==> MEM ([],q) (ht_full_archive st) \/ ht_recorded src base grant lines st ([],q))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_file_pass;ht_file_end;HT_OPTION_GUARD;option_INJ;
                PAIR_EQ;ht_full_live;ht_full_db;ht_full_archive;GSYM ALL_MEM;
                ht_recorded;ht_exports;MEM_MAP;MEM_FILTER;EXISTS_PAIR_THM;FST;SND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[MEM_MAP;MEM_FILTER;EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[];
    REWRITE_TAC[ht_file_pass;HT_BIND] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`
       (CONJUNCTS_THEN2 (LABEL_TAC "step") ASSUME_TAC))) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
      [`s:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;
       `ds:ht_entry list`;`ps:term list`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[HT_CUT_RECORD;HT_BEFORE_RECORD];ALL_TAC] THEN
    USE_THEN "step" (fun th ->
      REWRITE_TAC[ht_recorded;th;option_INJ;UNWIND_THM1;MATCH_MP HT_ARCHIVE_RECORD th]) THEN
    MESON_TAC[]]);;

let ht_proof_claim = new_definition
 `ht_proof_claim src base past bs hp <=>
    ?ls. ht_read_lines bs = SOME ls /\
         ht_recorded src base (ht_cut_grants ht_flt_policy past) ls ht_full_initial hp`;;

let ht_series_claim = new_recursive_definition list_RECURSION
 `(ht_series_claim src [] base past hp <=> F) /\
  (ht_series_claim src (CONS bs files) base past hp <=>
     ht_proof_claim src base past bs hp \/
     ?es more. ht_file_add src base past bs = SOME(es,more) /\
               ht_series_claim src files es more hp)`;;

let HT_MERGE_RETAINS_BASE = prove
 (`!base ds es. ht_cut_merge base ds = SOME es ==> ht_retains es base`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_cut_merge;option_INJ;ht_retains] THEN MESON_TAC[];
    REWRITE_TAC[ht_cut_merge;HT_BIND;ht_cut_insert] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `mid:ht_entry list`
      (CONJUNCTS_THEN2 (fun th -> FIRST_X_ASSUM (ASSUME_TAC o C MATCH_MP th)) MP_TAC)) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_OPTION_GUARD;option_INJ] THEN
    ASM_MESON_TAC[ht_retains;MEM]]);;

let HT_FILE_ADD_CLAIMS = prove
 (`!src base past bs es more.
    ht_cut_context ht_flt_policy base past /\ ht_file_add src base past bs = SOME(es,more) ==>
    ht_retains es base /\
    (!h p. ht_proof_claim src base past bs (h,p) ==> ht_xproof ht_flt_policy es h p) /\
    (!q. MEM q more ==> MEM q past \/ ht_proof_claim src base past bs ([],q))`,
  REWRITE_TAC[ht_file_add;HT_BIND;EXISTS_PAIR_THM;FST;SND;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base")
    (X_CHOOSE_THEN `ls:(num list)list` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ds:ht_entry list` (X_CHOOSE_THEN `ps:term list`
      (CONJUNCTS_THEN2 (LABEL_TAC "pass")
       (X_CHOOSE_THEN `result:ht_entry list` STRIP_ASSUME_TAC))))))) THEN
  SUBST_ALL_TAC (ASSUME `result = es:ht_entry list`) THEN
  SUBST1_TAC (SYM (ASSUME `APPEND ps past = more:term list`)) THEN
  SUBGOAL_THEN `ht_full_live (ht_cut_grants ht_flt_policy past) ht_full_initial`
    (fun th -> USE_THEN "pass" (fun run ->
       STRIP_ASSUME_TAC(MATCH_MP HT_FILE_PASS (CONJ th run)) THEN
       STRIP_ASSUME_TAC(REWRITE_RULE[ht_full_initial;ht_full_archive;MEM]
                        (MATCH_MP HT_RECORDED_FILE (CONJ th run))))) THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_cut_context ht_flt_policy es past /\ ht_retains es ds`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HT_CUT_MERGE];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_proof_claim;ht_full_initial;option_INJ;UNWIND_THM1;MEM_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_MERGE_RETAINS_BASE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_CUT_PROOF THEN
    MAP_EVERY EXISTS_TAC [`past:term list`;`ds:ht_entry list`] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_SERIES_CLAIMS = prove
 (`!src files base past ds ps.
    ht_cut_context ht_flt_policy base past /\ ht_file_series src files base past = SOME(ds,ps) ==>
    ht_retains ds base /\
    (!h p. ht_series_claim src files base past (h,p) ==> ht_xproof ht_flt_policy ds h p) /\
    (!q. MEM q ps ==> MEM q past \/ ht_series_claim src files base past ([],q))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_file_series;ht_series_claim;option_INJ;PAIR_EQ;ht_retains] THEN MESON_TAC[];
    REWRITE_TAC[ht_file_series;HT_BIND;EXISTS_PAIR_THM;FST;SND] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base")
     (X_CHOOSE_THEN `mid:ht_entry list` (X_CHOOSE_THEN `more:term list`
       (CONJUNCTS_THEN2 (LABEL_TAC "file") (LABEL_TAC "tail"))))) THEN
    USE_THEN "base" (fun b -> USE_THEN "file" (fun f ->
      let m = MATCH_MP HT_FILE_ADD (CONJ b f) in
      USE_THEN "tail" (fun t ->
        FIRST_X_ASSUM (fun ih -> STRIP_ASSUME_TAC
          (MATCH_MP (SPECL [`mid:ht_entry list`;`more:term list`;`ds:ht_entry list`;`ps:term list`] ih)
             (CONJ m t))) THEN
        ASSUME_TAC (MATCH_MP HT_FILE_SERIES (CONJ m t))) THEN
      STRIP_ASSUME_TAC (MATCH_MP HT_FILE_ADD_CLAIMS (CONJ b f)))) THEN
    ASM_REWRITE_TAC[ht_series_claim;option_INJ;PAIR_EQ;RIGHT_EXISTS_AND_THM;
                    GSYM CONJ_ASSOC;UNWIND_THM1] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ht_retains];
      MAP_EVERY X_GEN_TAC [`k:term list`;`p:term`] THEN
      DISCH_THEN DISJ_CASES_TAC THENL
       [MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP] HT_CUT_TRANSPORT) THEN
        MAP_EVERY EXISTS_TAC [`ht_flt_policy`;`mid:ht_entry list`] THEN
        ASM_MESON_TAC[HT_THEORY_SIGNATURE;ht_cut_context];
        ASM_MESON_TAC[]];
      ASM_MESON_TAC[]]]);;

let HT_CHECK_REQUEST_HISTORY = prove
 (`!gs files n. ht_check_requests gs files = SOME n ==>
    ?src ds. ht_same_language gs n src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!h p. ht_series_claim src files [] [] (h,p) ==>
                 ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds)
                   (IMAGE ht_to_view (set_of_list h)) (ht_to_view p)) /\
             (!p. ht_nonstandard gs p ==>
                  (?q. ht_series_claim src files [] [] ([],q) /\ ht_discharge p q) /\
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`,
  REWRITE_TAC[ht_check_requests;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  SUBGOAL_THEN `ht_cut_context ht_flt_policy [] []` (LABEL_TAC "init") THENL
   [REWRITE_TAC[ht_cut_context;ht_theory;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` (CONJUNCTS_THEN2 (LABEL_TAC "goals")
     (X_CHOOSE_THEN `ds:ht_entry list` (X_CHOOSE_THEN `ps:term list`
       (CONJUNCTS_THEN2 (LABEL_TAC "files") (CONJUNCTS_THEN2 (LABEL_TAC "confirm") ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`] THEN
  SUBST1_TAC (SYM (ASSUME `LENGTH (qs:term list) = n`)) THEN
  USE_THEN "init" (fun init -> USE_THEN "files" (fun run ->
    STRIP_ASSUME_TAC (MATCH_MP HT_SERIES_CLAIMS (CONJ init run)) THEN
    USE_THEN "goals" (fun spec -> USE_THEN "confirm" (fun cf ->
      STRIP_ASSUME_TAC (MATCH_MP HT_CONFIRM
        (CONJ spec (CONJ (MATCH_MP HT_FILE_SERIES (CONJ init run)) cf))))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_PLAIN];
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "confirm" (MP_TAC o REWRITE_RULE[ht_confirm;ht_answers;GSYM ALL_MEM;GSYM EX_MEM]) THEN
      ASM_MESON_TAC[HT_NONSTANDARD;MEM];ASM_MESON_TAC[]]]);;
