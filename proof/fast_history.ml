(* The abstract state forgets slot numbers. db is the image of the
   currently live theorem slots. In particular removing a whole nursery
   only restricts db, even when both areas store the same sequent. *)
needs "../proof/fast_infer.ml";;

let ht_fast_declare = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_fast_declare es db (HPDefine n b t) <=>
     ht_psym_fresh es n /\ ht_pgood es t b /\ ht_pclosed t /\
     ALL (\x. MEM x (ht_plain_vars b)) (ht_ptmvars t)) /\
  (ht_fast_declare es db (HPSubset n k a r vs b p) <=>
     ht_pop_fresh es n k /\ ht_psym_fresh es a /\ ht_psym_fresh es r /\ ~(a = r) /\
     ht_ordered_names vs /\ ALL (\v. MEM v vs) (ht_ptmvars p) /\ ALL (\v. MEM v (ht_ptmvars p)) vs /\
     ht_plain_ok (ht_parity es) b /\ ht_pgood es p (HFunT b HBoolT) /\ ht_pclosed p /\
     ?w. ht_pgood es w b /\ db ({}:ht_view_tm->bool) (ht_plain_view (HAppM p w)))`;;

let HT_FAST_DECLARE = prove
 (`!axs es db d. ht_fast_archive axs es db /\ ht_fast_declare es db d
    ==> ht_pupdate axs es d`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_entry_INDUCT THEN
  REWRITE_TAC[ht_fast_declare;ht_pupdate;ht_fast_archive] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `w:ht_plain_tm` THEN ASM_REWRITE_TAC[GSYM HT_FAST_EMPTY] THEN ASM_MESON_TAC[]);;

(* Only the current archive is available to an inference or declaration.
   A DEF record declares and then publishes its equation. TDEF2 can
   publish either bijection with a different variable via instantiation.
   AX must be authorized even when the file selects a different END. *)
let ht_fast_history_RULES,ht_fast_history_INDUCT,ht_fast_history_CASES =
 new_inductive_definition
 `ht_fast_history axs [] (\h p. F) /\
  (!es db d. ht_fast_history axs es db /\ ht_fast_declare es db d
             ==> ht_fast_history axs (CONS d es) db) /\
  (!es db g q. ht_fast_history axs es db /\ FINITE g /\ ht_fast_infer axs es db g q
             ==> ht_fast_history axs es (\h p. h = g /\ p = q \/ db h p)) /\
  (!es db keep. ht_fast_history axs es db /\ (!h p. keep h p ==> db h p)
             ==> ht_fast_history axs es keep)`;;

let HT_FAST_HISTORY = prove
 (`!axs es db. ht_fast_history axs es db ==>
      ht_ptheory axs es /\ ht_fast_archive axs es db`,
  GEN_TAC THEN MATCH_MP_TAC ht_fast_history_INDUCT THEN
  REWRITE_TAC[ht_ptheory] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_fast_archive];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HT_FAST_DECLARE]; ASM_MESON_TAC[ht_fast_archive;HT_FAST_MORE]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_fast_archive] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2
      (CONJUNCTS_THEN SUBST1_TAC) ASSUME_TAC) THENL
     [ASM_MESON_TAC[HT_FAST_INFER];ASM_MESON_TAC[ht_fast_archive]];
    REWRITE_TAC[ht_fast_archive] THEN MESON_TAC[]]);;

let HT_FAST_END = prove
 (`!axs es db p. ht_fast_history axs es db /\ db {} p ==>
      ht_ptheory axs es /\ ht_pderives axs es {} p`,
  MESON_TAC[HT_FAST_HISTORY;ht_fast_archive;HT_FAST_EMPTY]);;

(* A walk may have fixed only a prefix of the final map. This version
   takes the matched representatives provided by the walk, including any
   renamed binders, and checks their hypotheses in the old archive. *)
let HT_FAST_FUSION = prove
 (`!axs es db h c active fixed passed sub g q t.
    db h (ht_plain_view c) /\
    ht_plain_replacements (ht_parity es) (ht_psymbol es) sub /\
    ht_fast_map active sub /\ fixed SUBSET set_of_list sub /\
    (!x a. (x,a) IN passed ==> ht_fast_guard sub x a) /\
    (!p. p IN h ==> ?u v. p = ht_plain_view u /\ ht_fast_match active fixed passed u v /\
         (ht_plain_view v IN g \/ ht_fast_supplies db g (ht_plain_view v))) /\
    ht_fast_match active fixed passed c t /\ ht_fast_finish db g (ht_plain_view t) q
    ==> ht_fast_infer axs es db g q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (GEN_ALL (el 9 (CONJUNCTS (SPEC_ALL ht_fast_infer_RULES)))) THEN
  MAP_EVERY EXISTS_TAC [`h:ht_view_tm->bool`;`ht_plain_view c`;`sub:(ht_plain_tm#ht_plain_tm)list`] THEN
  ASM_REWRITE_TAC[ht_fast_premises] THEN
  SUBGOAL_THEN `!u v. ht_fast_match active fixed passed u v ==>
                       ht_view_subst sub (ht_plain_view u) = ht_plain_view v` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_FAST_COMMIT THEN
    MAP_EVERY EXISTS_TAC [`active:string->ht_plain_type->bool`;
      `fixed:(ht_plain_tm#ht_plain_tm)->bool`;`passed:(string#ht_plain_type)->bool`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
