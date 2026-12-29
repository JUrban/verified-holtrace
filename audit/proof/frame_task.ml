(* The unpruned export numbers operators in the order of the HOL Light
   bootstrap followed by x86/proofs/base.ml. Each trace starts from the
   primitive signature. As with multi.50 the task has no extra pins. *)
needs "../../proof/startup_model.ml";;

let ht_probe_index n =
  assoc n ["1",3;"option",8;"list",9;"tybit0",20;"word",22;
           "component",24;"address_uarch_event",25;"x86state",45];;

let ht_plain_framer = new_definition
 (mk_eq(`ht_plain_framer:ht_plain_tm`,ht_reflect_plain_term ht_probe_index ht_frame_spec));;

let ht_framer_target = new_definition
 `ht_framer_target = ht_encode_tm ht_plain_framer`;;

let HT_FRAMER_DECODE = prove
 (`ht_decode_tm ht_framer_target = ht_plain_framer`,
  REWRITE_TAC[ht_framer_target;HT_DECODE_TM]);;

let ht_frame_tokens target plain =
  let pieces = PURE_REWRITE_CONV [target;plain;
     ht_encode_tm;ht_encode_type;ht_expected_term] (mk_comb(`ht_expected_term`,lhs(concl target))) in
  let heads = [`ht_expected_type`;`ht_expected_name`] in
  let chunks = find_terms (fun q -> is_comb q && mem (rator q) heads) (rand(concl pieces)) in
  CONV_RULE (RAND_CONV (ONCE_REWRITE_CONV (map ht_typed_compute chunks))) pieces;;

let ht_frame_words tokens =
  let nil = `[]:num list` in
  let rec flatten tm acc =
    if tm = nil then acc else
    let h,args = strip_comb tm in
    match fst(dest_const h),args with
      | "CONS",[x;xs] -> dest_small_numeral x::flatten xs acc
      | "APPEND",[xs;ys] -> flatten xs (flatten ys acc)
      | _ -> failwith "unexpected symbolic framer vector" in
  flatten (rand(concl tokens)) [];;


let HT_FRAMER_TOKENS = ht_frame_tokens ht_framer_target ht_plain_framer;;
let ht_framer_words = ht_frame_words HT_FRAMER_TOKENS;;

let HT_FRAMER_FORMED =
  let compute = ht_language_compute
   [ht_framer_target;ht_plain_framer;ht_encode_tm;ht_encode_type] in
  EQT_ELIM(compute
    `ht_wt ht_framer_target /\ typeof ht_framer_target = Bool /\ ht_closed_rhs ht_framer_target`);;

let HT_FRAMER_FIELDS = MATCH_MP HT_LIBRARY_FIELDS HT_FRAMER_FORMED;;
let HT_FRAMER_SOUND = ht_library_sound HT_FRAMER_FIELDS HT_FRAMER_DECODE;;

let HT_FRAMER_MACHINE =
  ht_library_instance `ht_framer_target` `ht_plain_framer` HT_FRAMER_SOUND;;

let HT_START_FRAMER_MACHINE =
  ht_start_library `ht_framer_target` `ht_plain_framer` HT_FRAMER_MACHINE;;

(* Emit only after reflection, goal reduction and the machine instance. *)
let ht_write_frame_words words path =
  let oc = open_out_bin path in
  output_string oc (String.concat " " (map string_of_int words) ^ "\n");
  close_out oc;;

let ht_write_framer = ht_write_frame_words ht_framer_words;;
