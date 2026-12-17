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
