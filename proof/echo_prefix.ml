(* Split at the actual last byte of the file. The caller cannot
   hide a partial record, even when the appendix would complete it. *)
needs "../../proof/echo_copy.ml";;
needs "../../proof/scale_sound.ml";;

let HT_ECHO_LINES = prove
 (`!bs xs ls ys.
    ht_lines xs = SOME ys /\
    ht_lines (APPEND bs (CONS 10 xs)) = SOME ls ==>
    ?h t. ht_lines (APPEND bs [10]) = SOME(CONS h t) /\
          ls = CONS h (APPEND t ys)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;ht_lines;ht_bind;ht_push] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[ht_bind;ht_push;option_INJ;CONS_11;UNWIND_THM1;UNWIND_THM2;APPEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `[]:num list` THEN EXISTS_TAC `[]:(num list)list` THEN REWRITE_TAC[APPEND];
    ONCE_REWRITE_TAC[APPEND] THEN ONCE_REWRITE_TAC[ht_lines] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `zs:(num list)list` STRIP_ASSUME_TAC o REWRITE_RULE[HT_BIND])) THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      STRIP_ASSUME_TAC (MATCH_MP th (CONJ h i))))) THEN
    FIRST_X_ASSUM (MP_TAC o check (fun h -> fst(strip_comb(lhs(concl h))) = `ht_push`)) THEN
    ASM_REWRITE_TAC[ht_push;HD;TL;ht_bind;NOT_CONS_NIL] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;CONS_11;
       UNWIND_THM1;UNWIND_THM2;APPEND]) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THENL
     [MAP_EVERY EXISTS_TAC [`[]:num list`;`CONS (h':num list) t'`];
      MAP_EVERY EXISTS_TAC [`CONS (h:num) h'`;`t':(num list)list`]] THEN REWRITE_TAC[APPEND]]);;

let HT_ECHO_SPLIT = prove
 (`!bs xs ls ys.
    ht_lines xs = SOME ys /\ ht_read_lines (APPEND (APPEND bs [10]) xs) = SOME ls ==>
    ?lines. ht_read_lines (APPEND bs [10]) = SOME lines /\ ls = APPEND lines ys`,
  REWRITE_TAC[HT_HEADER_LINES;GSYM APPEND_ASSOC;APPEND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP HT_ECHO_LINES) THEN
  REWRITE_TAC[CONS_11] THEN MESON_TAC[]);;

let ht_echo_run = new_recursive_definition list_RECURSION
 `(ht_echo_run policy [] st = SOME st) /\
  (ht_echo_run policy (CONS l ls) st =
    ht_bind (ht_full_record policy l st) (ht_echo_run policy ls))`;;

let HT_ECHO_CUT = prove
 (`!lines policy more st r.
   ht_full_fold policy (APPEND lines more) st = SOME r ==>
   ?u. ht_echo_run policy lines st = SOME u /\ ht_full_fold policy more u = SOME r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_full_fold;ht_echo_run;HT_BIND;option_INJ] THENL
   [MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN ASM_MESON_TAC[]]);;

let HT_ECHO_RUN = prove
 (`!lines policy st u.
   ht_full_live policy st /\ ht_echo_run policy lines st = SOME u ==>
   ht_full_live policy u /\
   (!hp. MEM hp (ht_full_archive u) <=>
         MEM hp (ht_full_archive st) \/ ht_has_claim policy lines st hp)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_echo_run;option_INJ;ht_has_claim] THEN MESON_TAC[];
    REWRITE_TAC[ht_echo_run;HT_BIND;ht_has_claim] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      STRIP_ASSUME_TAC (MATCH_MP th (CONJ (MATCH_MP HT_FULL_RECORD (CONJ h i))
        (ASSUME `ht_echo_run policy t x = SOME u`)))))) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN EQ_TAC THENL
     [ASM_MESON_TAC[HT_FULL_ARCHIVE_SOURCE];
      ASM_MESON_TAC[HT_FULL_ARCHIVE_CLAIM;HT_FULL_ARCHIVE_GROWS;option_INJ]]]);;

let ht_echo_edge = new_definition
 `ht_echo_edge bs extra = if bs = [] then [] else CONS (LAST bs) extra`;;

let ht_echo_well_formed = new_definition
 `ht_echo_well_formed bs ds lines <=>
    ht_read_lines bs = SOME lines /\
    ?tys tms db names req.
     ht_echo_run ht_flt_policy lines ht_full_initial = SOME(ds,tys,tms,db,names,req) /\
     ht_full_replaceable req`;;

let HT_ECHO_FRAME = prove
 (`!bs xs ls ys.
    ~(ht_echo_edge bs xs = []) /\ HD(ht_echo_edge bs xs) = 10 /\
    ht_lines (TL(ht_echo_edge bs xs)) = SOME ys /\
    ht_read_lines (APPEND bs xs) = SOME ls ==>
    ?lines. ht_read_lines bs = SOME lines /\ ls = APPEND lines ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_edge] THEN COND_CASES_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL;HD;TL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `APPEND (BUTLAST bs) [10] = bs` ASSUME_TAC THENL
   [ASM_MESON_TAC[APPEND_BUTLAST_LAST];ALL_TAC] THEN
  MP_TAC(SPECL [`BUTLAST(bs:num list)`;`xs:num list`;`ls:(num list)list`;`ys:(num list)list`] HT_ECHO_SPLIT) THEN
  ASM_REWRITE_TAC[]);;

let HT_ECHO_HITS = prove
 (`!lines src ds ys ps hp bs.
     ht_signature ds /\ ht_retains ds src /\ ht_read_lines bs = SOME lines /\
     ht_echo_rows ys src [] [] F = SOME ps /\
     ht_full_fold ht_flt_policy (APPEND lines ys) ht_full_initial = SOME(ds,hp)
     ==> ht_echo_well_formed bs ds lines /\
         (!q. MEM q ps ==> ?p. ht_has_claim ht_flt_policy lines ht_full_initial ([],p) /\ ACONV p q) /\
         (!h p. ht_has_claim ht_flt_policy lines ht_full_initial (h,p) ==> ht_xproof ht_flt_policy ds h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[EXISTS_PAIR_THM] o MATCH_MP HT_ECHO_CUT) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
     SUBST_ALL_TAC (REWRITE_RULE[FST] (MATCH_MP HT_ECHO_STATIC (CONJ (MATCH_MP HT_ECHO_TAGS h) i))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_full_live;ht_full_db;ht_full_archive;
    ht_full_initial;MEM;GSYM ALL_MEM] o MATCH_MP (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
       (SPEC_ALL HT_ECHO_RUN)) (SPEC `ht_flt_policy` HT_TD_INITIAL))) THEN
  let row = REWRITE_RULE[APPEND] (SPECL [`ys:(num list)list`;`src:ht_entry list`;
        `[]:type list`;`[]:term list`;`F`] HT_ECHO_ROWS) in
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(REWRITE_RULE[GSYM ALL_MEM;ht_echo_origin]
      (MATCH_MP row (CONJ h (CONJ i (CONJ j k))))))))) THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_echo_well_formed] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_full_initial;FORALL_PAIR_THM;FST;SND]) THEN
  REWRITE_TAC[ht_full_initial] THEN ASM_MESON_TAC[]);;
