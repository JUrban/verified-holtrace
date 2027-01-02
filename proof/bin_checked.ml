(* The separate audit target tracks the machine-code port as it grows.
   This list contains component theorems, not a whole-program claim. *)
needs "../../proof/bin_comb.ml";;

let ht_bin_theorems =
 [HT_BIN_APPLY_RAW;HT_BIN_APP;HT_BIN_APPLY;
  HT_BIN_LIVE;HT_BIN_FRESH;HT_BIN_RESET;HT_BIN_CHILD_ADD;HT_BIN_CHILD_RESET;
  HT_BIN_GRAPH_EMPTY;HT_BIN_GRAPH_RESET;HT_BIN_GRAPH_ADD;
  HT_BIN_APPLY_FRAME;HT_BIN_NODE_DISJOINT;HT_BIN_KEEP_ROW;HT_BIN_KEEP_LIVE;
  HT_BIN_UPDATE;HT_BIN_INSERT;HT_BIN_GUARD_RAW;HT_BIN_ALLOWED;
  HT_BIN_GUARD_READ;HT_BIN_COMB_BYTES;HT_BIN_COMB_SPACE;HT_BIN_COMB] @ ht_fast_theorems;;
