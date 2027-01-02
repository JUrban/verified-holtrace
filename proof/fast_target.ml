(* The fast format has a single END. The independent specification is a
   HOLTrace statement file with exactly one nonstandard X. All symbols
   defined in it are pinned. The nine names behind the axiom policy have
   fixed meanings even when both input files agree on a different body. *)
needs "../proof/fast_history.ml";;
needs "../proof/statement_reader.ml";;
needs "../proof/request_names.ml";;
needs "../proof/plain_fermat.ml";;

let ht_fast_target = new_definition
 `ht_fast_target gs src ds q <=>
    ht_read_statements gs = SOME(src,[q]) /\
    ht_wt q /\ typeof q = Bool /\ ht_in_language src q /\
    ht_signature ds /\ ht_retains ds src /\ ht_standard_meanings ds`;;

let ht_fast_answer = new_definition
 `ht_fast_answer gs <=>
    ?src ds q. ht_fast_target gs src ds q /\
      ht_ptheory (set_of_list ht_pflt_axioms) (MAP ht_translate ds) /\
      ht_pderives (set_of_list ht_pflt_axioms) (MAP ht_translate ds) {} (ht_to_view q)`;;

let HT_FAST_ANSWER = prove
 (`!gs src ds q db.
    ht_fast_target gs src ds q /\
    ht_fast_history (set_of_list ht_pflt_axioms) (MAP ht_translate ds) db /\
    db {} (ht_to_view q)
    ==> ht_fast_answer gs`,
  REWRITE_TAC[ht_fast_answer] THEN MESON_TAC[HT_FAST_END]);;

(* A split anywhere in the bytes is chosen by the auditor. An X cannot
   be hidden by choosing only the last occurrence in the goals file. *)
let HT_FAST_ANSWER_X = prove
 (`!gs. ht_fast_answer gs ==>
    ?src ds. ht_signature src /\ ht_signature ds /\ ht_retains ds src /\
       ht_standard_meanings ds /\
       ht_ptheory (set_of_list ht_pflt_axioms) (MAP ht_translate ds) /\
       (!pre args rest.
          ht_read_lines gs = SOME(APPEND pre (CONS (CONS 88 args) rest)) ==>
          ?s p. ht_statement_prefix pre ht_statement_start = SOME s /\
                ht_full_axiom (FST(SND(SND s))) args = SOME p /\
                (ht_flt_policy p \/
                  ht_in_language src p /\ ht_wt p /\ typeof p = Bool /\
                  ht_pderives (set_of_list ht_pflt_axioms) (MAP ht_translate ds)
                              {} (ht_to_view p)))`,
  GEN_TAC THEN REWRITE_TAC[ht_fast_answer;ht_fast_target] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`ds:ht_entry list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_READ_STATEMENTS_SIGNATURE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`gs:num list`;`src:ht_entry list`;`[q:term]`;
     `pre:(num list)list`;`args:num list`;`rest:(num list)list`] HT_READ_STATEMENTS_X) THEN
  ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

(* Specialization for the stronger independently pinned FLT task. The
   history still includes every checked auxiliary declaration. *)
let HT_FAST_FERMAT = prove
 (`!ds db. ht_signature ds /\ ht_retains ds ht_flt_plan /\
      ht_fast_history (set_of_list ht_pflt_axioms) (MAP ht_translate ds) db /\
      db {} (ht_to_view ht_flt_goal) ==>
      ht_pflt_result (MAP ht_translate ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`set_of_list ht_pflt_axioms`;`MAP ht_translate ds`;
    `db:(ht_view_tm->bool)->ht_view_tm->bool`;`ht_to_view ht_flt_goal`] HT_FAST_END) THEN
  ASM_REWRITE_TAC[ht_to_view;HT_PFLT_GOAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_in_language ds ht_flt_goal` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_RETAIN_LANGUAGE;HT_FLT_GOAL];ALL_TAC] THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`ht_flt_goal`] HT_TRANSLATE_BODY) THEN
  ASM_REWRITE_TAC[HT_FLT_GOAL;HT_PFLT_GOAL;HT_PLAIN_BOOL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_pflt_result;GSYM HT_PFLT_PLAN;MEM_MAP] THEN ASM_MESON_TAC[ht_retains]);;
