(* The definition and its t claim compare against two different
   fields of the same descriptor, on opposite sides of its cursor. *)
needs "../../proof/outer_tables.ml";;
needs "../../proof/outer_extra.ml";;

let ht_outer_compare_place = new_definition
 `ht_outer_compare_place pc stack layout root pins <=>
    let area = ht_oc_area stack,3146120 in
    ht_space layout /\
    ALL (nonoverlapping area) (ht_regions layout) /\
    ALL (nonoverlapping area)
      [(word(pc+15185),3578);(FST layout,408);(word(pc+6691),316)] /\
    ht_pins_clear root pins [area]`;;

let HT_OUTER_CTX_WORDS =
  let common = [`ctx:int64`;`area:int64`] in
  GENL common (SPECL (common @ [`3146120`]) HT_SHARED_CTX_WORDS);;

let HT_OUTER_REFS =
  let vs,_ = strip_forall ht_shared_refs_spec in
  let common,_ = chop_list 8 vs in
  GENL (common @ [`stack:int64`])
    (SPECL (common @ [`ht_oc_area stack`;`3146120`]) HT_SHARED_REFS);;
