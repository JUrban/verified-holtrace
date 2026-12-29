(* Exact linked bytes for the definition-aware driver. The audit checks
   the general machine theorem and both library specializations. *)
needs "../../proof/outer.ml";;
needs "../../proof/outer_verify.ml";;
needs "../../proof/outer_basis.ml";;
needs "../../proof/foundations.ml";;
needs "../../proof/exists_unique.ml";;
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
needs "../../proof/flex_dynamic.ml";;
needs "../../proof/flex_slice.ml";;
needs "../../proof/flex_semantic.ml";;
needs "../../proof/classical_machine.ml";;

let ht_outer_program = new_definition
 `ht_outer_program tail = APPEND ht_manifest_mc (APPEND (ht_exports_program tail) ht_opaquegate_mc)`;;

let HT_OUTER_LENGTH = prove
 (`LENGTH (ht_outer_program ht_ten_tail) = 18877`,
  REWRITE_TAC[ht_outer_program;LENGTH_APPEND;HT_EXPORTS_LENGTH;fst HT_MF_EXEC;fst HT_OG_EXEC;ARITH]);;

let HT_OUTER_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) (ht_outer_program ht_ten_tail) <=>
     bytes_loaded s (word pc) ht_manifest_mc /\
     bytes_loaded s (word(pc+114)) (ht_exports_program ht_ten_tail) /\
     bytes_loaded s (word((pc+114)+15185)) ht_opaquegate_mc`,
  REWRITE_TAC[ht_outer_program;bytes_loaded_append;GSYM WORD_ADD;fst HT_MF_EXEC;HT_EXPORTS_LENGTH]);;

let ht_check_outer = ht_check_section
  (REWRITE_RULE[ht_exports_program;ht_nine_program] ht_outer_program)
  (ht_manifest_mc::ht_opaquegate_mc::ht_exportgate_mc::ht_slash_mc::ht_ten_defs) `ht_ten_tail`;;
