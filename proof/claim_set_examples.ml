(* The exact and set policies agree on the original fixtures. These
   small examples distinguish ordering, substitution and binder names. *)
needs "Model/make.ml";;
needs "../proof/claim_set_semantic.ml";;
needs "../proof/compute.ml";;

let ht_set_compute =
  let cs = ht_pure_compset() in
  Compute.add_thms [ht_set_check;ht_set_replay;ht_set_step;ht_matches;ht_unique_hyps] cs;
  Compute.WEAK_CBV_CONV cs;;

let ht_set_run fn bytes =
  let xs = mk_list(List.init (String.length bytes) (fun i ->
    mk_small_numeral (Char.code bytes.[i])),`:num`) in
  ht_set_compute (mk_comb(fn,xs));;

let ht_set_fixture name = ht_fixture ("../tests/" ^ name ^ ".50");;

let ht_set_eval name = ht_set_run `ht_set_check` (ht_set_fixture name);;

let HT_ORDER_FILE = ht_set_eval "order";;
let HT_COLLAPSE_FILE = ht_set_eval "collapse";;
let HT_ALPHA_FILE = ht_set_eval "alpha";;

let HT_ORDER_SEMANTIC = MATCH_MP HT_SET_SEMANTIC HT_ORDER_FILE;;
let HT_COLLAPSE_SEMANTIC = MATCH_MP HT_SET_SEMANTIC HT_COLLAPSE_FILE;;
let HT_ALPHA_SEMANTIC = MATCH_MP HT_SET_SEMANTIC HT_ALPHA_FILE;;
let HT_SET_PURE_FILE = ht_set_eval "pure";;
let HT_SET_PURE_SEMANTIC = MATCH_MP HT_SET_SEMANTIC HT_SET_PURE_FILE;;

let ht_set_reject fn bytes =
  let th = ht_set_run fn bytes in
  if hyp th <> [] || rand(concl th) <> `NONE:(term list#term)option`
  then failwith "expected rejected claim" else th;;

let ht_exact_differences =
  map (fun n -> ht_set_reject `ht_check` (ht_set_fixture n)) ["order";"collapse";"alpha"];;

let ht_set_bad_claim (name,oldline,newline) =
  let lines = String.split_on_char '\n' (ht_set_fixture name) in
  if length(filter ((=) oldline) lines) <> 1 then failwith "ambiguous test mutation";
  ht_set_reject `ht_set_check` (String.concat "\n"
    (map (fun s -> if s = oldline then newline else s) lines));;

let ht_set_rejections = map ht_set_bad_claim
  ["order","t$!#","t!#"; "order","t$!#","t$#";
   "order","t$!#","t$#!#"; "order","t$!#","t$$!#";
   "order","t$!#","t$!$"; "order","P@!","P!@";
   "collapse","t%!","t%%!"; "collapse","t%!","t!"; "collapse","S!#$","S!$#";
   "alpha","f#!!","f#@!"];;

