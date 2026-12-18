(* Separate HOL process. Instantiate the shared control and store proofs
   with the typed driver, so their code assertions hold in the same state. *)
needs "../../proof/outer.ml";;
needs "../../proof/acover.ml";;
needs "../../proof/ordered.ml";;
needs "../../proof/ajoin.ml";;
needs "../../proof/opindex.ml";;
needs "../../proof/opfresh.ml";;
needs "../../proof/apins.ml";;
needs "../../proof/subset_names.ml";;
needs "../../proof/anames.ml";;
needs "../../proof/acheck.ml";;
needs "../../proof/tystamp.ml";;
needs "../../proof/ascheme.ml";;
needs "../../proof/atypes.ml";;
needs "../../proof/ainsert_code.ml";;
needs "../../proof/ainsert.ml";;
needs "../../proof/ainstall.ml";;
needs "../../proof/bijlookup.ml";;
needs "../../proof/bijuse.ml";;
needs "../../proof/bijapp.ml";;
needs "../../proof/bijcore_app.ml";;
needs "../../proof/bijcore.ml";;
needs "../../proof/bijlaw.ml";;
needs "../../proof/bijclaim_pred.ml";;
needs "../../proof/bijclaim.ml";;
needs "../../proof/dread.ml";;
needs "../../proof/bijselect.ml";;
needs "../../proof/bijpublish.ml";;
needs "../../proof/bijtheorem.ml";;
needs "../../proof/typed_goals.ml";;
needs "../../proof/typed_pins.ml";;
needs "../../proof/typed_program.ml";;
needs "../../proof/typed_drive.ml";;
needs "../../proof/typed_verify.ml";;
needs "../../proof/typed_entry.ml";;
needs "../../proof/typed_seed.ml";;
needs "../../proof/typed_route.ml";;
needs "../../proof/typed_d.ml";;
needs "../../proof/typed_t.ml";;
needs "../../proof/typed_stack.ml";;
needs "../../proof/typed_b.ml";;
needs "../../proof/typed_a.ml";;
needs "../../proof/anchor_route.ml";;
needs "../../proof/anchor_compare.ml";;
needs "../../proof/anchor_finish.ml";;
needs "../../proof/type_store.ml";;
needs "../../proof/scheme_plain.ml";;
needs "../../proof/manifest_fresh.ml";;
needs "../../proof/defhead_equation.ml";;

needs "../../proof/typed_eof.ml";;
needs "../../proof/typed_reset.ml";;
needs "../../proof/typed_state.ml";;
needs "../../proof/typed_dispatch.ml";;
needs "../../proof/typed_vectors.ml";;
needs "../../proof/typed_post.ml";;
needs "../../proof/typed_memory.ml";;
needs "../../proof/typed_agree.ml";;
needs "../../proof/typed_ranges.ml";;
needs "../../proof/typed_axiom.ml";;
needs "../../proof/typed_instance.ml";;
needs "../../proof/typed_transition.ml";;
needs "../../proof/typed_companion.ml";;
needs "../../proof/typed_cases.ml";;

let HT_TD_IDENTICAL = prove
 (`ht_drive_mc = ht_typeddrive_mc`,
  REWRITE_TAC[ht_drive_mc;ht_typeddrive_mc]);;

let HT_TD_EOF_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_EOF_SITE;;
let HT_TD_SETUP = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_RUN_PREPARE;;
let HT_TD_RECORD_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_RECORDS;;
let HT_TD_GATE_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_GATE;;
let HT_TD_POST_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_POST_ACCEPT;;
let HT_TD_CHECKER = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_CONDITIONAL;;
let HT_TD_D_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_D_CASE;;
let HT_TD_B_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_B_CASE;;
let HT_TD_PARTIAL = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_REDUCED;;
