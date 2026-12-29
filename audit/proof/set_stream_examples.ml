(* Execute the set checker with a forward cursor. Omit the batch
   definition of ht_set_drain and the theorem relating the two paths. *)
needs "../../proof/set_stream.ml";;
needs "../../proof/compute.ml";;

let ht_set_stream_run =
  let cs = ht_pure_compset() in
  Compute.add_thms
   [HT_SET_DRAIN_EMPTY;HT_SET_DRAIN_MORE;ht_set_stream_check;ht_take_line;
    HT_SET_ADVANCE_EMPTY;INST [`CONS (x:num) xs`,`line:num list`] (SPEC_ALL HT_SET_ADVANCE);
    ht_set_step;ht_matches;ht_unique_hyps;ht_finish_state;ht_magic;ht_strip;ht_initial;
    VAL_WORD;DIMINDEX_8] cs;
  Compute.add_conv (`(=):byte->byte->bool`,2,CHANGED_CONV WORD_REDUCE_CONV) cs;
  let compute = Compute.WEAK_CBV_CONV cs in
  fun bytes ->
    let xs = mk_list(List.init (String.length bytes) (fun i ->
      mk_comb(`word:num->byte`,mk_small_numeral(Char.code bytes.[i]))),`:byte`) in
    compute (mk_comb(`ht_set_stream_check`,xs));;

let ht_set_stream_files =
  map (fun n ->
    let bytes = ht_fixture ("../../tests/" ^ n ^ ".50") in
    MATCH_MP HT_SET_STREAM_SOUND (ht_set_stream_run bytes))
    ["pure";"order";"collapse";"alpha"];;

let ht_set_stream_bad =
  let change name before after =
    let bytes = ht_fixture ("../../tests/" ^ name ^ ".50") in
    let lines = String.split_on_char '\n' bytes in
    if length(filter ((=) before) lines) <> 1 then failwith "non-unique line";
    String.concat "\n" (map (fun l -> if l = before then after else l) lines) in
  map (fun bs ->
    let th = ht_set_stream_run bs in
    if hyp th <> [] || rand(concl th) <> `NONE:(term list#term)option`
    then failwith "set stream expected rejection" else th)
   ["";"HOLTrace 1\n";"HOLTrace 1\n\n";change "order" "t$!#" "t!#";
    change "order" "P@!" "P!@";change "alpha" "f#!!" "f#@!";
    change "collapse" "t%!" "t%%!"];;

