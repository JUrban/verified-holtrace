(* The byte evaluator runs in the logic. Pin both the opaque statement
   and the definition of T. An equivalent expansion is not the same claim. *)
needs "../proof/opaque_stream.ml";;
needs "../proof/compute.ml";;

let ht_opaque_compute =
  let cs = ht_pure_compset() in
  Compute.add_thms
   [ht_opaque_check;ht_opaque_fold;ht_opaque_initial;ht_opaque_finish;
    ht_opaque_advance;ht_opaque_claim;ht_newest_claim;ht_defeq;ht_named_permitted;
    ht_read_intro;ht_fresh;ht_tyvars;ht_tmvars;ht_sealed;ht_user_var;
    ht_opaque_term;ht_opaque_node;ht_binder_ok;ht_user;ht_const;ht_try;
    ht_specializes;ht_origin;ht_bindings;ht_set_step;ht_matches;ht_unique_hyps] cs;
  Compute.WEAK_CBV_CONV cs;;

let ht_opaque_eval bytes =
  let xs = mk_list(List.init (String.length bytes) (fun i ->
    mk_small_numeral (Char.code bytes.[i])),`:num`) in
  ht_opaque_compute (mk_comb(`ht_opaque_check`,xs));;

let ht_opaque_fixture name = ht_fixture ("../tests/" ^ name ^ ".50");;

let ht_opaque_example name expected =
  let th = ht_opaque_eval (ht_opaque_fixture name) in
  if not (aconv (rand(concl th)) expected) then failwith ("wrong opaque result for " ^ name);
  MATCH_MP HT_OPAQUE_SOUND th;;

let ht_opaque_truth =
 `SOME([("T",Comb (Comb (Equal (Fun Bool Bool)) (Abs "vp" Bool (Var "vp" Bool)))
                  (Abs "vp" Bool (Var "vp" Bool)))],
       []:term list,Var "cT" Bool)`;;

let HT_OPAQUE_TRUTH = ht_opaque_example "truth" ht_opaque_truth;;

let HT_OPAQUE_OMITTED =
  let eq = `Comb (Comb (Equal Bool) (Var "cT" Bool)) (Var "cT" Bool)` in
  ht_opaque_example "omitted" (subst [eq,`Var "cT" Bool`] ht_opaque_truth);;

let HT_OPAQUE_CONJ = MATCH_MP HT_OPAQUE_SOUND (ht_opaque_eval (ht_opaque_fixture "conj"));;

let ht_opaque_pure_examples = map (fun name ->
  MATCH_MP HT_OPAQUE_PURE (ht_opaque_eval (ht_opaque_fixture name)))
  ["alpha";"order";"collapse";"pure"];;

(* In omitted.50 the variable T is slot 1 and the constant T is slot 9.
   Both are of type bool. The proof of T = T has no free variables. *)
let ht_opaque_after bytes = ht_opaque_eval (ht_opaque_fixture "omitted" ^ bytes);;

let HT_OPAQUE_USER_INST =
  let th = ht_opaque_after "S!1#\nt!\n" in
  let got = MATCH_MP HT_OPAQUE_SOUND th in
  if not (aconv (concl got) (concl HT_OPAQUE_OMITTED)) then failwith "T instance mismatch";
  got;;

let ht_opaque_reject th =
  if not (aconv (rand(concl th)) `NONE:((string#term)list#term list#term)option`)
  then failwith "expected opaque rejection" else th;;

let ht_opaque_bad (source,before,after) =
  let lines = String.split_on_char '\n' (ht_opaque_fixture source) in
  if length(filter ((=) before) lines) <> 1 then failwith "ambiguous opaque mutation";
  ht_opaque_reject (ht_opaque_eval (String.concat "\n"
    (map (fun s -> if s = before then after else s) lines)));;

let ht_opaque_rejections =
  map (fun tail -> ht_opaque_reject (ht_opaque_after tail))
      ["S!##\nt!\n";"f$##\n";"c%F\n";"c!T\n";"F#!\nt!\n"] @
  map ht_opaque_bad
      ["truth","t9","t7";"truth","C!T","C!T\nC!T";"truth","C!T","C!F";
       "truth","C!T","c%T\nC!T";"truth","e%^!","e%^$";
       "order","t$!#","t$#!#";"collapse","t%!","t%%!"];;

let HT_OPAQUE_SIDECONDITIONS = EQT_ELIM (ht_opaque_compute
 `(~ht_sealed (Var "vx" Bool) [] /\
   ht_sealed (Var "cx" Bool) [] /\
   ~ht_named_permitted (HAbs (Var "cx" Bool) 0) /\
   ~ht_named_permitted (HInst 0 [Var "vx" Bool,Var "cx" Bool]) /\
   ht_specializes [("I",Abs "vx" (Tyvar "A") (Var "vx" (Tyvar "A")))] "I" (Fun Bool Bool) /\
   ~ht_specializes [("I",Abs "vx" (Tyvar "A") (Var "vx" (Tyvar "A")))] "I" (Fun Bool Ind))`);;
