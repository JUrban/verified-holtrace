(* The comparison vectors for the extended driver are computed from
   explicit statements. They are independent of all trace files. *)
needs "../../proof/fermat_goal.ml";;
needs "../../proof/type_rules.ml";;
needs "../../proof/expect_tokens.ml";;

let ht_box_target = new_definition
 `ht_box_target =
    let id = Abs "vx" (Tyvar "A") (Var "vx" (Tyvar "A")) in
    let pred = Comb (Equal (Fun (Tyvar "A") (Tyvar "A"))) id in
    SND (ht_bijections 3 "pack" "unpack" ["A"] pred)`;;

let ht_prime_target = new_definition
 (let tm = `!p:num. p = 1 \/ prime p <=> !n. n divides p ==> n = 1 \/ n = p` in
  if dest_thm ONE_OR_PRIME <> ([],tm) then failwith "unexpected ONE_OR_PRIME";
  mk_eq(`ht_prime_target:term`,ht_flt_term tm));;

let ht_typed_compute = ht_language_compute
 [ht_expected_term;ht_expected_type;ht_expected_name;ht_bijections;
  ht_box_target;ht_prime_target;ht_flt_goal;ht_flt_axioms];;

let HT_TYPED_TARGETS = ht_typed_compute
 `MAP ht_expected_term (APPEND [ht_box_target;ht_prime_target;ht_flt_goal] ht_flt_axioms)`;;

let ht_typed_text =
  let vector tm = String.concat " " (map (string_of_int o dest_small_numeral) (dest_list tm)) in
  String.concat "\n" (map vector (dest_list(rand(concl HT_TYPED_TARGETS)))) ^ "\n";;

let () =
  if ht_fixture "../../tests/typed.tokens" <> ht_typed_text then
    failwith "incorrect typed targets or axioms";;
