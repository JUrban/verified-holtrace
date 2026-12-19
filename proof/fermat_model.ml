(* Validity in every interpretation of the checked theory. The
   existence of such an interpretation is a separate obligation. *)
needs "../proof/subset_model.ml";;
needs "../proof/plain_fermat.ml";;

let HT_PFLT_VALID = prove
 (`!es. ht_pflt_result es ==>
    !(u:ht_cosmos) m d v.
      ht_models u m (set_of_list ht_pflt_axioms) es /\ m d v ==>
      ht_veval u d v [] (ht_plain_view ht_pflt_goal) = ht_bit u T`,
  REWRITE_TAC[ht_pflt_result] THEN MESON_TAC[HT_MODEL_CLOSED]);;

let HT_FLT_CHECK_VALID = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==>
    !(u:ht_cosmos) m d v.
      ht_models u m (set_of_list ht_pflt_axioms) (MAP ht_translate ds) /\ m d v ==>
      ht_veval u d v [] (ht_plain_view ht_pflt_goal) = ht_bit u T`,
  MESON_TAC[HT_PFLT_VALID;HT_FLT_CHECK_PLAIN]);;
