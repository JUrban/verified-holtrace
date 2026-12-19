(* Proof-producing end-to-end reductions with a genuinely polymorphic
   type introduction. The postulate policy is empty. *)
needs "../proof/full_compute.ml";;

let ht_full_example bytes =
  let xs = mk_list(List.init (String.length bytes) (fun i ->
    mk_small_numeral (Char.code bytes.[i])),`:num`) in
  ht_full_compute (mk_comb(`ht_full_check (\p. F)`,xs));;

let ht_box_bytes = ht_fixture "../tests/box.50";;
let HT_BOX_FILE = ht_full_example ht_box_bytes;;

let HT_BOX_RESULT =
  let expected = ht_full_compute
   `let id = Abs "vx" (Tyvar "A") (Var "vx" (Tyvar "A")) in
    let pred = Comb (Equal (Fun (Tyvar "A") (Tyvar "A"))) id in
    SOME([HSubset "box" 3 "pack" "unpack" ["A"] pred],[]:term list,
         SND (ht_bijections 3 "pack" "unpack" ["A"] pred))` in
  if not (aconv (rand(concl HT_BOX_FILE)) (rand(concl expected))) then
    failwith "incorrect subset or representation theorem";
  MATCH_MP HT_FULL_SOUND HT_BOX_FILE;;

let ht_box_reject (src,dst) =
  let lines = String.split_on_char '\n' ht_box_bytes in
  if length(filter ((=) src) lines) <> 1 then failwith ("bad mutation: "^src);
  let bs = String.concat "\n" (map (fun s -> if s = src then dst else s) lines) in
  let th = ht_full_example bs in
  if rand(concl th) <> `NONE:(ht_entry list#term list#term)option`
  then failwith ("expected rejection of " ^ dst) else th;;

let ht_box_rejections = map ht_box_reject
 ["R#","X!";
  "A#@!]box]pack]unpack]A]","A#@@]box]pack]unpack]A]";
  "A#@!]box]pack]unpack]A]","A#@!]box]pack]pack]A]";
  "A#@!]box]pack]unpack]A]","A#@!]box]pack]unpack]B]";
  "A#@!]box]pack]unpack]A]","A#@!]box]pack]unpack]A]A]";
  "A#@!]box]pack]unpack]A]","A#@!]box]pack]unpack]";
  "A#@!]box]pack]unpack]A]","A#@!]box]pack]unpack]A";
  "b1$box","b0box";"b1$box","b1$ind";"D!","D@";"D!","D!!";
  "e0!#","e0!!"];;

let HT_FULL_PURE_FILE = MATCH_MP HT_FULL_SOUND
  (ht_full_example (ht_fixture "../tests/pure.50"));;

let HT_FULL_TRUTH_FILE = MATCH_MP HT_FULL_SOUND
  (ht_full_example (ht_fixture "../tests/truth.50"));;
