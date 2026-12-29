(* The reserved leaf occurs in concrete constructor codes but cannot
   be the substitute for a type variable in the extended language. *)
needs "../outer-proof/scheme_return.ml";;
needs "../../proof/type_stamp.ml";;
needs "../outer-proof/live_regions.ml";;

let HT_GUARDED_LEAF = prove
 (`!sub. ALL (\p. ~(FST p = Ind)) sub ==>
        !x. ~(TYPE_SUBST sub (Tyvar x) = Ind)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;TYPE_SUBST;HT_TM_REV;REV_ASSOCD;type_DISTINCT] THEN
  STRIP_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TYPE_SUBST]);;

let HT_GUARDED_PROPER = prove
 (`!sigty l r. ht_type_ok sigty l /\ ht_type_ok sigty r /\ ht_guarded_instance l r
      ==> ht_proper_instance sigty l r`,
  REWRITE_TAC[ht_guarded_instance;ht_proper_instance] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `sub:(type#type)list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`sigty:num->num->bool`;`l:type`] HT_TYPE_OK_BINDINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o SPEC `sub:(type#type)list`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GUARDED_LEAF]);;

let HT_SCHEME_PROPER = prove
 (`!pc stack tb names types a b l r ra sigty.
    types (val a) l /\ types (val b) r /\ ht_type_ok sigty l /\ ht_type_ok sigty r ==>
    ensures x86
     (\s. ht_poly_site pc stack tb names types s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = a /\ read RDX s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_proper_instance sigty l r))
     (ht_visit_post stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_guarded_instance l r)` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[HT_GUARDED_PROPER];
    MATCH_MP_TAC HT_SCHEME_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;

(* Frame the entire theorem store across either return from the matcher. *)
let HT_SCHEME_STORES =
  GEN_ALL(DISCH_ALL(BETA_RULE (MATCH_MP HT_STORE_SCRATCH
    (UNDISCH(SPEC_ALL HT_SCHEME_PROPER)))));;
