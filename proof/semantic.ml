(* Pure HOL, with the finite ind_model used by Model/modelset.ml. *)
needs "Model/make.ml";;
needs "../proof/kernel.ml";;

let HT_SEMANTIC = prove
 (`!ins h p. ht_run ins [] (h,p) ==> h |= p`,
  MESON_TAC[HT_SOUND; HOL_IS_SOUND]);;

needs "../proof/native.ml";;

let HT_PURE_SEMANTIC = prove
 (`!bs h p. ht_pure bs h p ==> h |= p`,
  MESON_TAC[HT_PURE_SOUND; HOL_IS_SOUND]);;

needs "../proof/read.ml";;
needs "../proof/types.ml";;
needs "../proof/streams.ml";;
needs "../proof/parser.ml";;

let HT_RESOLVED_SEMANTIC = prove
 (`!bs ins h p. ht_resolve bs = SOME ins /\ ht_run ins [] (h,p) ==>
                ht_pure bs h p /\ (h |- p) /\ (h |= p)`,
  MESON_TAC[HT_RESOLVED_SOUND;HOL_IS_SOUND]);;

needs "../proof/calculate.ml";;

let HT_CHECK_SEMANTIC = prove
 (`!bs h p. ht_check bs = SOME(h,p) ==> (h |- p) /\ (h |= p)`,
  MESON_TAC[HT_CHECK_SOUND;HOL_IS_SOUND]);;

needs "../proof/evaluate.ml";;
let HT_PURE_FILE_SEMANTIC = MATCH_MP HT_CHECK_SEMANTIC HT_PURE_FILE;;

let HT_EXPAND_SEMANTIC = prove
 (`!bs env h p. ht_expand bs = SOME(env,h,p) ==>
                 ht_context env /\ (h |- p) /\ (h |= p)`,
  MESON_TAC[HT_EXPAND_SOUND;HOL_IS_SOUND]);;

let HT_TRUTH_EXPANDED = MATCH_MP HT_EXPAND_SEMANTIC HT_TRUTH_FILE;;
let HT_OMITTED_EXPANDED = MATCH_MP HT_EXPAND_SEMANTIC HT_OMITTED_FILE;;

let HT_NAMED_SEMANTIC = prove
 (`!bs defs p. ht_named_goal bs defs p ==>
     ht_named_context defs /\
     ?q. ht_erase (ht_flatten_ctx defs) p = SOME q /\ ([] |- q) /\ ([] |= q)`,
  MESON_TAC[HT_NAMED_GOAL;HOL_IS_SOUND]);;

let HT_TRUTH_SEMANTIC = MATCH_MP (REWRITE_RULE[ht_named_goal] HT_NAMED_SEMANTIC)
                                 HT_NAMED_TRUTH;;

needs "../proof/conj.ml";;
let HT_CONJ_SEMANTIC = MATCH_MP (REWRITE_RULE[ht_named_goal] HT_NAMED_SEMANTIC)
                                HT_NAMED_CONJ_FILE;;

needs "../proof/claim_set_examples.ml";;

needs "../proof/direct.ml";;
needs "../proof/local_subst.ml";;
needs "../proof/local_inst.ml";;
needs "../proof/projected.ml";;
needs "../proof/opaque_archive.ml";;
needs "../proof/opaque_examples.ml";;
needs "../proof/expansion.ml";;
needs "../proof/expansion_subst.ml";;
needs "../proof/expansion_sound.ml";;
needs "../proof/expansion_slice.ml";;
needs "../proof/type_stamp.ml";;
needs "../proof/fermat_slice.ml";;
needs "../proof/full_fermat.ml";;
needs "../proof/full_examples.ml";;
needs "../proof/type_slots.ml";;
needs "../proof/type_instance.ml";;
needs "../proof/plain_language.ml";;
needs "../proof/plain_view.ml";;
needs "../proof/plain_binary.ml";;
needs "../proof/plain_derivation.ml";;
needs "../proof/plain_context.ml";;
needs "../proof/plain_theory.ml";;
needs "../proof/plain_fermat.ml";;
needs "../proof/fermat_model.ml";;
needs "../proof/fermat_existence.ml";;
needs "../proof/host_logic.ml";;
needs "../proof/host_bits.ml";;
needs "../proof/host_arithmetic.ml";;
needs "../proof/host_fermat.ml";;
needs "../proof/universe_codes.ml";;
needs "../proof/universe_infinite.ml";;
needs "../proof/cut_link.ml";;
needs "../proof/cut_examples.ml";;
needs "../proof/implicit_examples.ml";;
needs "../proof/retire_examples.ml";;
needs "../proof/reuse_examples.ml";;
