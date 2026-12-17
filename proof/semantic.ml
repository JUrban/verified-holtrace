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
