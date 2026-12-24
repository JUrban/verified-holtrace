(* The matcher implements a type instance in the direct syntax. *)
needs "../outer-proof/scheme_proper.ml";;
needs "../../proof/type_instance.ml";;

let HT_SCHEME_PLAIN =
  GEN_ALL(REWRITE_RULE[HT_ENCODE_OK;HT_PLAIN_PROPER]
    (INST [`ht_encode_type pat`,`l:type`;`ht_encode_type ty`,`r:type`]
      (SPEC_ALL HT_SCHEME_PROPER)));;
