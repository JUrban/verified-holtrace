(* Try spelling a declaration with the right side of a copied equation
   or the predicate on the left of the second bijection. This supplies
   candidates only. The gate checks alpha-equivalence and still demands
   the complete exact vector for every chosen declaration. *)
needs "../../proof/binder_rules.ml";;

let ht_pick_body = new_recursive_definition option_RECURSION
 (`(ht_pick_body NONE t = t:term) /\
   (ht_pick_body (SOME p) t = FST (p:term#term))`);;

let ht_suggest_body = new_recursive_definition option_RECURSION
 (`(ht_suggest_body NONE = Equal Bool) /\
   (ht_suggest_body (SOME p) = ht_pick_body (ht_app (FST p)) (SND p))`);;

let ht_spell_list = new_recursive_definition list_RECURSION
 `(ht_spell_list ws d [] = d) /\
  (ht_spell_list ws d (CONS p ps) =
     let e = ht_set_body d (ht_suggest_body (ht_dest_eq p)) in
     if ht_binder_match d e /\ MEM (ht_anchor_words e) ws then e
     else ht_spell_list ws d ps)`;;

let ht_spell = new_definition
 `ht_spell ws ps d =
    if MEM (ht_anchor_words d) ws then d else ht_spell_list ws d ps`;;

let HT_SPELL = prove
 (`!ws ps d. ht_binder_match d (ht_spell ws ps d)`,
  GEN_TAC THEN SUBGOAL_THEN `!ps d. ht_binder_match d (ht_spell_list ws d ps)`
    ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ht_spell_list;LET_DEF;LET_END_DEF;CONJUNCT1 HT_BINDER_MATCH] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_spell] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT1 HT_BINDER_MATCH]]);;

let ht_spell_choose = new_recursive_definition list_RECURSION
 `(ht_spell_choose [] w = HDefine "" (Equal Bool)) /\
  (ht_spell_choose (CONS p ps) w =
    if FST p = (w:num list) then SND p else ht_spell_choose ps w)`;;
