(* An original claim supplies the requested theorem after a checked
   instantiation of its type variables, modulo bound term names. *)
needs "../../proof/echo_identify.ml";;
needs "../../proof/request_answer.ml";;

let HT_ECHO_DISCHARGE = prove
 (`!policy ds p q t. ht_in_language ds p /\ ht_xproof policy ds [] q /\
     ACONV q t /\ ht_discharge p t
    ==> ht_pderives (IMAGE ht_decode_tm policy) (MAP ht_translate ds) {} (ht_to_view p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_discharge;GSYM HT_LOCAL_ACONV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_in_language ds q` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_FORMED;ALL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_view_inst (ht_goal_sub t p) (ht_to_view q) = ht_to_view p`
   (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM HT_VIEW_CODE_INJ;HT_VIEW_CODE_INST] THEN
    ASM_SIMP_TAC[GSYM (SPEC `ds:ht_entry list` HT_TO_VIEW)];
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_pderives;set_of_list;IMAGE_CLAUSES] o
      MATCH_MP HT_XPROOF_PLAIN) THEN
    REWRITE_TAC[ht_pderives] THEN DISCH_THEN (fun th ->
      ACCEPT_TAC (REWRITE_RULE[IMAGE_CLAUSES]
       (MATCH_MP (ht_plain_rule 10) (CONJ th
         (SPECL [`t:term`;`p:term`;`ht_parity (MAP ht_translate ds)`] HT_GOAL_SUB))))) ]);;
