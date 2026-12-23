(* The proposer pairs variables by position. The final comparison takes
   place on alpha classes, after a simultaneous type instantiation in
   the direction from the known theorem to the requested statement. *)
needs "../proof/request_names.ml";;
needs "../proof/request_files.ml";;

let ht_goal_sub = new_definition
 `ht_goal_sub q p =
    let f = ht_swaps (ht_make_swaps (ht_tmvars q) (ht_tmvars p)) in
    MAP (\x. HVarT (f x),x) (ht_tmvars q)`;;

let ht_discharge = new_definition
 `ht_discharge p q <=>
    ht_linst (ht_encode_sub (ht_goal_sub q p)) (ht_localize q []) = ht_localize p []`;;

let HT_GOAL_SUB = prove
 (`!q p sigty. ALL (\a. ht_plain_ok sigty (FST a)) (ht_goal_sub q p)`,
  REWRITE_TAC[ht_goal_sub;LET_DEF;LET_END_DEF;ALL_MAP;o_DEF;FST] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[ht_plain_ok_RULES]);;

let HT_DISCHARGE = prove
 (`!policy ds p q. ht_in_language ds p /\ ht_xproof policy ds [] q /\ ht_discharge p q
    ==> ht_pderives (IMAGE ht_decode_tm policy) (MAP ht_translate ds) {} (ht_to_view p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_discharge] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_in_language ds q` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_FORMED;ALL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_view_inst (ht_goal_sub q p) (ht_to_view q) = ht_to_view p`
   (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM HT_VIEW_CODE_INJ;HT_VIEW_CODE_INST] THEN
    ASM_SIMP_TAC[GSYM (SPEC `ds:ht_entry list` HT_TO_VIEW)];
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_pderives;set_of_list;IMAGE_CLAUSES] o
      MATCH_MP HT_XPROOF_PLAIN) THEN
    REWRITE_TAC[ht_pderives] THEN DISCH_THEN (fun th ->
      ACCEPT_TAC (REWRITE_RULE[IMAGE_CLAUSES]
       (MATCH_MP (ht_plain_rule 10) (CONJ th
         (SPECL [`q:term`;`p:term`;`ht_parity (MAP ht_translate ds)`] HT_GOAL_SUB))))) ]);;

let ht_answers = new_definition
 `ht_answers src ds ps qs <=>
    ALL (\p. ht_wt p /\ typeof p = Bool /\
             ht_in_language (ht_shared src ds) p /\ ht_in_language ds p /\
             EX (ht_discharge p) ps) qs`;;

let HT_ANSWERS = prove
 (`!src ds ps qs. ht_cut_context ht_flt_policy ds ps /\ ht_answers src ds ps qs ==>
    !p. MEM p qs ==>
        ht_in_language (ht_shared src ds) p /\
        ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) {} (ht_to_view p)`,
  REWRITE_TAC[ht_cut_context;ht_answers;GSYM ALL_MEM;GSYM EX_MEM] THEN
  MESON_TAC[HT_DISCHARGE]);;
