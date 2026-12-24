(* Execute the forward checker by kernel reduction on real file bytes.
   The reduction set deliberately omits the equivalence theorem. *)
needs "../../proof/record_step.ml";;
needs "../../proof/compute.ml";;

let HT_DRAIN_EVAL = prove
 (`!n bs st. ht_drain n bs st =
     if bs = [] then ht_finish_state st
     else if n = 0 then NONE
     else ht_bind (ht_take_line bs)
       (\p. ht_bind (ht_advance (MAP val (FST p)) st)
                   (\st'. ht_drain (n-1) (SND p) st'))`,
  INDUCT_TAC THEN REWRITE_TAC[ht_drain;NOT_SUC;ARITH_RULE `SUC k - 1 = k`]);;

let HT_ADVANCE_CONS = INST [`CONS (x:num) xs`,`line:num list`] (SPEC_ALL ht_advance);;

let ht_stream_eval =
  let cs = ht_pure_compset() in
  Compute.add_thms
   [HT_DRAIN_EVAL;ht_take_line;ht_stream_check;HT_ADVANCE_EMPTY;HT_ADVANCE_CONS;
    ht_finish_state;
    ht_magic;ht_strip;ht_initial;VAL_WORD;DIMINDEX_8] cs;
  Compute.add_conv (`(=):byte->byte->bool`,2,CHANGED_CONV WORD_REDUCE_CONV) cs;
  let compute = Compute.WEAK_CBV_CONV cs in
  fun bytes ->
    let xs = mk_list(List.init (String.length bytes) (fun i ->
      mk_comb(`word:num->byte`,mk_small_numeral(Char.code bytes.[i]))),`:byte`) in
    compute (mk_comb(`ht_stream_check`,xs));;

let ht_stream_bytes = ht_fixture "../../tests/pure.50";;

let HT_STREAM_FILE =
  let th = ht_stream_eval ht_stream_bytes in
  if hyp th <> [] || not(aconv (rand(concl th))
    `SOME([]:term list,
      Comb (Comb (Equal Bool) (Comb (Abs "p" Bool (Var "p" Bool)) (Var "p" Bool)))
            (Var "p" Bool))`)
  then failwith "incorrect forward conclusion" else th;;

let HT_STREAM_CONCLUSION = MATCH_MP HT_STREAM_SOUND HT_STREAM_FILE;;

let ht_stream_rejections =
  let bytes = ht_stream_bytes in
  let change before after =
    let lines = String.split_on_char '\n' bytes in
    if length(filter ((=) before) lines) <> 1 then failwith "non-unique line";
    String.concat "\n" (map (fun l -> if l = before then after else l) lines) in
  map (fun bs ->
    let th = ht_stream_eval bs in
    if hyp th <> [] || rand(concl th) <> `NONE:(term list#term)option`
    then failwith "forward parser expected rejection" else th)
   ["";change "HOLTrace 1" "HOLTrace 2";change "aA" "a\000";change "aA" "";
    change "R!" "X!";change "T!$#" "T!#$";change "F#!" "F!!";
    change "V$!" "V$!\nt!";change "B#" "B!";
    String.sub bytes 0 (String.length bytes - 1);bytes ^ "R!\n"];;
