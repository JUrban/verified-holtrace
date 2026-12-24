(* The byte-level theorems do not require any test files or reductions
   of concrete inputs. The examples audit these and the instances. *)
needs "../proof/request_count.ml";;
needs "../proof/request_history.ml";;
needs "../proof/request_image.ml";;

let ht_request_theorems =
 [HT_CHECK_GOALS;HT_CHECK_REQUESTS;HT_CHECK_REQUEST_HISTORY;
  HT_REQUEST_COUNT;HT_GOAL_COUNT;HT_READ_GOALS_X;HT_SPEC_MEM;
  HT_COMPARE_NAMES;HT_SWAPS_INJ;HT_SWAPS_FIXED;HT_STANDARD_MEANINGS;
  HT_AXIOM_BASIS;HT_FILE_SERIES;HT_FILE_PASS;HT_DISCHARGE;
  HT_PROOF_INDEX;HT_IMAGE_LINK];;
