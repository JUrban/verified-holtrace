(* Same HOL statement, with the type operator numbers of the pruned
   bootstrap. No constants, axioms or mathematical results are imported. *)
needs "../../proof/frame_task.ml";;

let ht_pruned_index n =
  assoc n ["1",3;"option",8;"list",9;"tybit0",17;"word",19;
           "component",21;"address_uarch_event",22;"x86state",41];;

let ht_plain_pruned_framer = new_definition
 (mk_eq(`ht_plain_pruned_framer:ht_plain_tm`,ht_reflect_plain_term ht_pruned_index ht_frame_spec));;

let ht_pruned_framer_target = new_definition
 `ht_pruned_framer_target = ht_encode_tm ht_plain_pruned_framer`;;

let HT_PRUNED_FRAMER_DECODE = prove
 (`ht_decode_tm ht_pruned_framer_target = ht_plain_pruned_framer`,
  REWRITE_TAC[ht_pruned_framer_target;HT_DECODE_TM]);;

let HT_PRUNED_FRAMER_TOKENS = ht_frame_tokens ht_pruned_framer_target ht_plain_pruned_framer;;
let ht_pruned_framer_words = ht_frame_words HT_PRUNED_FRAMER_TOKENS;;

let HT_PRUNED_FRAMER_FORMED =
  let compute = ht_language_compute
   [ht_pruned_framer_target;ht_plain_pruned_framer;ht_encode_tm;ht_encode_type] in
  EQT_ELIM(compute
    `ht_wt ht_pruned_framer_target /\ typeof ht_pruned_framer_target = Bool /\ ht_closed_rhs ht_pruned_framer_target`);;

let HT_PRUNED_FRAMER_FIELDS = MATCH_MP HT_LIBRARY_FIELDS HT_PRUNED_FRAMER_FORMED;;
let HT_PRUNED_FRAMER_SOUND = ht_library_sound HT_PRUNED_FRAMER_FIELDS HT_PRUNED_FRAMER_DECODE;;

let HT_PRUNED_FRAMER_MACHINE =
  ht_library_instance `ht_pruned_framer_target` `ht_plain_pruned_framer` HT_PRUNED_FRAMER_SOUND;;

let HT_START_PRUNED_FRAMER_MACHINE =
  ht_start_library `ht_pruned_framer_target` `ht_plain_pruned_framer` HT_PRUNED_FRAMER_MACHINE;;

let ht_write_pruned_framer = ht_write_frame_words ht_pruned_framer_words;;
