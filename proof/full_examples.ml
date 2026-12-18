(* Proof-producing end-to-end reductions with a genuinely polymorphic
   type introduction. The postulate policy is empty. *)
needs "../proof/full_fermat.ml";;

let HT_PARAMETERS_EVAL = prove
 (`!tys n args. ht_read_parameters tys n args =
    if n = 0 then SOME([]:type list,args:num list) else
       ht_bind (ht_read_index (LENGTH tys) args) (\q.
       ht_bind (ht_read_parameters tys (n-1) (SND q)) (\r.
         SOME(CONS (EL (FST q) tys) (FST r),SND r)))`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ht_read_parameters;NOT_SUC;ARITH_RULE `SUC n - 1 = n`]);;

let HT_LEGAL_TYPES_EVAL =
  let clause t =
    REWRITE_CONV [ht_legal_types;distinctness "ht_rule";injectivity "ht_rule";
                  RIGHT_FORALL_IMP_THM;IMP_CONJ;FORALL_UNWIND_THM2;FORALL_UNWIND_THM1] t in
  map clause [`ht_legal_types ds (HRefl t)`;`ht_legal_types ds (HAssume t)`;
    `ht_legal_types ds (HBeta t)`;`ht_legal_types ds (HTrans i j)`;
    `ht_legal_types ds (HComb i j)`;`ht_legal_types ds (HAbs t i)`;
    `ht_legal_types ds (HEqmp i j)`;`ht_legal_types ds (HDeduct i j)`;
    `ht_legal_types ds (HInst i sub)`;`ht_legal_types ds (HType i tys)`];;

let ht_full_compute =
  let neg name = CONJUNCTS (distinctness name) in
  let both name = neg name @ map (CONV_RULE (RAND_CONV SYM_CONV) o SPEC_ALL) (neg name) in
  ht_language_compute (HT_LEGAL_TYPES_EVAL @ both "ht_request" @ both "ht_entry" @
   [injectivity "ht_entry";injectivity "ht_request";ht_full_check;ht_full_initial;
    ht_full_fold;ht_full_finish;ht_full_record;ht_kind;ht_full_type;HT_PARAMETERS_EVAL;
    ht_resolve_constructor;ht_full_node;ht_full_term;ht_full_define;ht_brackets;
    ht_descriptor;ht_subset_entry;ht_new_index;ht_full_subset;ht_full_companion;
    ht_full_axiom;ht_admissible;ht_arguments;ht_named_permitted;ht_full_replaceable;
    ht_full_install;ht_full_claim;ht_subset_test;ht_entry_facts;ht_defeq;ht_bijections;
    ht_set_step;ht_matches;ht_unique_hyps]);;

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
