(* The native handlers establish exactly the premises of publication.
   The database and declaration history may be arbitrary. *)
needs "../../proof/bin_basic_steps.ml";;

let ht_br_rule i = GEN_ALL(el i (CONJUNCTS (SPEC_ALL ht_fast_infer_RULES)));;

let HT_BR_REFLEXIVE = prove
 (`!axs es db live g sets i.
    live i /\ ~(i = word 0) /\ ht_pgood es (g i) (ht_bt_type (g i))
    ==> ht_pub_fact axs es db live g sets i i (word 0) []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC
    [ht_pub_fact;ht_bt_legal;ht_bh_legal;MEM;HT_BH_EMPTY;HT_BH_FORMS;ht_bt_sentence] THEN
  MATCH_MP_TAC (ht_br_rule 1) THEN ASM_REWRITE_TAC[]);;

let HT_BR_ASSUMPTION = prove
 (`!axs es db live g sets i l r.
    val i < 134217728 /\ ht_pgood es (g i) HBoolT /\ ht_dc_form live g i l r
    ==> ht_pub_fact axs es db live g sets l r (ht_seek_mark i) [i]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BT_GOOD THEN HT_BIN_HAVE HT_DC_LEGAL THEN
  ht_mt_reg `ht_dc_form` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dc_form]) THEN
  ASM_SIMP_TAC[ht_pub_fact;ht_bh_legal;MEM;HT_BH_ONE;HT_BH_FORMS] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC (ht_br_rule 2) THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;

let HT_BR_BETA_TYPE = prove
 (`!es x a t b. ht_pgood es t b ==>
     ht_bt_type (HAppM (HAbsM (ht_user x) a t) (HVarM (ht_user x) a)) = b`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_BT_TYPE THEN ASM_MESON_TAC[ht_plain_has_type_RULES]);;

let HT_BR_REDUCE = prove
 (`!axs es db live g sets i j x a.
    live i /\ live j /\ ~(j = word 0) /\
    g i = HAppM (HAbsM (ht_user x) a (g j)) (HVarM (ht_user x) a) /\
    ht_plain_ok (ht_parity es) a /\ ht_pgood es (g j) (ht_bt_type (g j))
    ==> ht_pub_fact axs es db live g sets i j (word 0) []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bt_type ((g:int32->ht_plain_tm) i) = ht_bt_type (g j)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BR_BETA_TYPE THEN
    EXISTS_TAC `es:ht_plain_entry list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `(g:int32->ht_plain_tm) i = HAppM (HAbsM (ht_user x) a (g j)) (HVarM (ht_user x) a)` MP_TAC THEN
  ASM_REWRITE_TAC[ht_pub_fact;ht_bt_legal;ht_bh_legal;MEM;HT_BH_EMPTY;HT_BH_FORMS;ht_bt_sentence] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ht_plain_view;GSYM ht_plain_abs] THEN
  MATCH_MP_TAC (ht_br_rule 3) THEN ASM_REWRITE_TAC[]);;
