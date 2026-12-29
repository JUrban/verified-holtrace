(* The same proof appears several times. The bank must distinguish
   the logical names even when the stored sequents are identical. *)
needs "../proof/reuse.ml";;
needs "../proof/retire_examples.ml";;

let HT_BANK_COMPUTE = prove
 (`!place slots n. ht_bank place slots n =
    if n = 0 then []
    else CONS (SND(slots(place(n-1)))) (ht_bank place slots (n-1))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[NOT_SUC;SUC_SUB1;ht_bank]);;

let ht_bank_compute = ht_language_compute (ht_full_clauses @
  [ht_implicit_record;ht_implicit_push;ht_implicit_emit;ht_fixed_rule;
   ht_bank_check;ht_bank_fold;HT_SAFE_COMPUTE;ht_allowed;ht_live_rule;
   ht_live_request;ht_bank_decode;ht_bank_live;ht_bank_room;ht_bank_pack;
   ht_bank_add;HT_BANK_COMPUTE;ht_owner;ht_reuse]);;

let ht_bank_test cap place bytes =
  let slots = vsubst [ht_cut_target,`p:term`] `\i:num. (0,[]:term list,p:term)` in
  ht_bank_compute (list_mk_comb (`ht_bank_check (\p. F)`,
                  [mk_small_numeral cap;place;slots;ht_cut_bytes bytes]));;

let ht_bank_single = ht_bank_test 1 `\i:num. 0`;;
let ht_bank_double = ht_bank_test 2 `\i:num. if i = 1 then 1 else 0`;;
let ht_bank_fresh = ht_bank_test 8 `\i:num. i`;;
let ht_bank_no = ht_cut_expect `NONE:(ht_entry list#term list#term)option`;;

let HT_BANK_EXAMPLE = ht_sparse_ok (ht_bank_double (ht_sparse_three ^ "IV@@\n"));;
let HT_BANK_EXAMPLE_SOUND = MATCH_MP HT_BANK_SOUND HT_BANK_EXAMPLE;;

let ht_bank_collisions =
 [ht_sparse_three ^ "IV##\n";
  ht_sparse_block ^ "V@@\nt!\n";
  ht_sparse_block ^ "S@\nt!\n";
  ht_sparse_block ^ "T@\nt!\n"];;

let ht_bank_controls =
  ht_sparse_ok (ht_bank_single (ht_sparse_block ^ "V!!\nt!\n")) ::
  map (fun text -> ht_sparse_ok (ht_bank_fresh text)) ht_bank_collisions;;

let ht_bank_rejections =
  ht_bank_no (ht_bank_double (hd ht_bank_collisions)) ::
  ht_bank_no (ht_bank_test 0 `\i:num. 0` (ht_implicit_prefix ^ "IR!\n")) ::
  ht_bank_no (ht_bank_test 1 `\i:num. i` ht_sparse_block) ::
  map (fun text -> ht_bank_no (ht_bank_single text)) ht_bank_collisions;;

(* Insert an equal second proof of the witness, then ask for the first. *)
let ht_bank_subset =
  let lines = tl (String.split_on_char '\n' (ht_fixture "../tests/box.50")) in
  let change = function
    | "A#@!]box]pack]unpack]A]" -> "R$\nt!\nA#@@]box]pack]unpack]A]"
    | s -> s in
  let bs = String.concat "\n" ("HOLTrace 1 implicit-1" :: map change lines) in
  let full = ht_bank_fresh bs in
  let r = rand(concl full) in
  if not (is_comb r && is_const(rator r) && fst(dest_const(rator r)) = "SOME")
  then failwith "box control rejected";
  [full; ht_bank_no (ht_bank_single bs)];;
