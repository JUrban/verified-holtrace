(* The prime and multi adapters request a statement in the checked
   trace theory. They currently supply no declaration vectors. *)
needs "../../proof/typed_requirements.ml";;

let ht_plain_prime = new_definition
 (let tm = `!p:num. p = 1 \/ prime p <=> !n. n divides p ==> n = 1 \/ n = p` in
  mk_eq(`ht_plain_prime:ht_plain_tm`,ht_pflt_term tm));;

let HT_PRIME_DECODE = prove
 (`ht_decode_tm ht_prime_target = ht_plain_prime`,
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_DECODE_TM] THEN
  REWRITE_TAC[ht_prime_target;ht_plain_prime;ht_encode_tm;ht_encode_type]);;

(* Multivariate/cauchy.ml, JORDAN_SCHOENFLIES_S2. Operator indices
   in this trace are 1 for pairs, 3 for one, 13 for real, 16 for cart
   and 21 for tybit1. These numbers refer to the checked history. *)
let ht_plain_jordan = new_definition
 (let bool = `HBoolT` and real = `HAppT 13 []`
  and point = `HAppT 16 [HAppT 13 [];HAppT 21 [HAppT 3 []]]`
  and line = `HAppT 16 [HAppT 13 [];HAppT 3 []]` in
  let fn a b = list_mk_comb(`HFunT`,[a;b]) in
  let product a b = mk_comb(`HAppT 1`,mk_list([a;b],`:ht_plain_type`)) in
  let path = fn line point and region = fn point bool and mapping = fn point point in
  let ty = function
    | "g" | "h" -> path | "z" | "x" | "y" -> point | "r" -> real
    | "f" | "f'" | "k" | "k'" -> mapping | _ -> failwith "unknown variable" in
  let app f x = list_mk_comb(`HAppM`,[f;x]) in
  let symbol x t = list_mk_comb(`HVarM`,[mk_string ("c"^x);t]) in
  let v x = list_mk_comb(`HVarM`,[mk_string ("v"^x);ty x]) in
  let pair a b x y =
    app (app (symbol "," (fn a (fn b (product a b)))) x) y in
  let bind q xs body = itlist (fun x t ->
     app (symbol q (fn (fn (ty x) bool) bool))
         (list_mk_comb(`HAbsM`,[mk_string ("v"^x);ty x;t]))) xs body in
  let rel n a b x y = app (app (symbol n (fn a (fn b bool))) x) y in
  let implies = rel "==>" bool bool and conj = rel "/\\" bool bool in
  let simple x = app (symbol "simple_path" (fn path bool)) (v x) in
  let image x = app (symbol "path_image" (fn path region)) (v x) in
  let sphere = app (symbol "sphere" (fn (product point real) region))
                    (pair point real (v "z") (v "r")) in
  let subset = rel "SUBSET" region region in
  let homeo a b f g =
    rel "homeomorphism" (product region region) (product mapping mapping)
      (pair region region a b) (pair mapping mapping (v f) (v g)) in
  let extends x a k f =
    bind "!" [x] (implies (rel "IN" point region (v x) a)
      (app (app (mk_comb(`HEqM`,point)) (app (v k) (v x))) (app (v f) (v x)))) in
  let s = image "g" and t = image "h" in
  let tm = bind "!" ["g";"h";"f";"f'";"z";"r"]
    (implies (end_itlist conj [simple "g";simple "h";subset s sphere;subset t sphere;
                                homeo s t "f" "f'"])
      (bind "?" ["k";"k'"] (end_itlist conj [homeo sphere sphere "k" "k'";
         extends "x" s "k" "f";extends "y" t "k'" "f'"]))) in
  mk_eq(`ht_plain_jordan:ht_plain_tm`,tm));;

let ht_jordan_target = new_definition
 `ht_jordan_target = ht_encode_tm ht_plain_jordan`;;

let HT_JORDAN_DECODE = prove
 (`ht_decode_tm ht_jordan_target = ht_plain_jordan`,
  REWRITE_TAC[ht_jordan_target;HT_DECODE_TM]);;

let ht_library_compute = ht_language_compute
 [ht_prime_target;ht_jordan_target;ht_plain_jordan;ht_encode_tm;ht_encode_type;
  ht_expected_term;ht_expected_type;ht_expected_name];;

(* The expanded statement contains over 20,000 words. Reduce each
   distinct type and name just once. Keep APPEND nodes in the theorem
   and check its literal chunks against the launcher's flat file. *)
let HT_JORDAN_TOKENS =
  let pieces = PURE_REWRITE_CONV [ht_jordan_target;ht_plain_jordan;
     ht_encode_tm;ht_encode_type;ht_expected_term] `ht_expected_term ht_jordan_target` in
  let heads = [`ht_expected_type`;`ht_expected_name`] in
  let chunks = find_terms (fun q -> is_comb q && mem (rator q) heads) (rand(concl pieces)) in
  CONV_RULE (RAND_CONV (ONCE_REWRITE_CONV (map ht_typed_compute chunks))) pieces;;

let () =
  let rec flatten tm acc =
    if tm = `[]:num list` then acc else
    let h,args = strip_comb tm in
    match fst(dest_const h),args with
      | "CONS",[x;xs] -> string_of_int(dest_small_numeral x)::flatten xs acc
      | "APPEND",[xs;ys] -> flatten xs (flatten ys acc)
      | _ -> failwith "unexpected symbolic multi vector" in
  let words = flatten (rand(concl HT_JORDAN_TOKENS)) [] in
  if ht_fixture "../../tests/multi.tokens" <> String.concat " " words ^ "\n" then
    failwith "incorrect multi statement";;

let HT_PRIME_FORMED = EQT_ELIM(ht_library_compute
 `ht_wt ht_prime_target /\ typeof ht_prime_target = Bool /\ ht_closed_rhs ht_prime_target`);;

let HT_JORDAN_FORMED = EQT_ELIM(ht_library_compute
 `ht_wt ht_jordan_target /\ typeof ht_jordan_target = Bool /\ ht_closed_rhs ht_jordan_target`);;

let ht_library_task = new_definition
 `ht_library_task g = ht_task_make(g,ht_flt_axioms,[])`;;

let HT_LIBRARY_FIELDS = prove
 (`!g. ht_wt g /\ typeof g = Bool /\ ht_closed_rhs g ==>
    ht_task_goal (ht_library_task g) = g /\
    ht_task_axioms (ht_library_task g) = ht_flt_axioms /\
    ht_task_plan (ht_library_task g) = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_library_task] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TASK_DATA THEN
  MP_TAC(REWRITE_RULE[ht_task_valid;HT_FERMAT_TASK] (SPEC `ht_fermat_task` HT_TASK_VALID)) THEN
  REWRITE_TAC[ht_task_valid;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]);;

let HT_PRIME_FIELDS = MATCH_MP HT_LIBRARY_FIELDS HT_PRIME_FORMED;;
let HT_JORDAN_FIELDS = MATCH_MP HT_LIBRARY_FIELDS HT_JORDAN_FORMED;;

let HT_LIBRARY_POLICY = prove
 (`!g. ht_task_axioms (ht_library_task g) = ht_flt_axioms ==>
       ht_task_policy (ht_library_task g) = ht_flt_policy`,
  REWRITE_TAC[FUN_EQ_THM;ht_task_policy;ht_flt_policy] THEN SIMP_TAC[]);;

let ht_library_result = new_definition
 `ht_library_result t es <=>
    ht_ptheory (set_of_list ht_pflt_axioms) es /\
    ht_pgood es t HBoolT /\ ht_pclosed t /\
    ht_pderives (set_of_list ht_pflt_axioms) es {} (ht_plain_view t)`;;

let HT_LIBRARY_SOUND = prove
 (`!g t bs ds.
    ht_task_goal (ht_library_task g) = g /\
    ht_task_axioms (ht_library_task g) = ht_flt_axioms /\
    ht_decode_tm g = t /\
    ht_task_check (ht_library_task g) bs = SOME ds /\
    ht_task_result (ht_library_task g) (MAP ht_translate ds) ==>
    ht_full_check ht_flt_policy bs = SOME(ds,[],g) /\
    ht_library_result t (MAP ht_translate ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_LIBRARY_POLICY) THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_TASK_ACCEPT) THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_task_result]) THEN
  ASM_REWRITE_TAC[ht_library_result;HT_PFLT_POLICY] THEN MESON_TAC[]);;

let ht_library_sound fields decode =
  let g = rhs(concl(CONJUNCT1 fields)) and t = rhs(concl decode) in
  REWRITE_RULE[fields;decode] (SPECL [g;t] HT_LIBRARY_SOUND);;

let HT_PRIME_SOUND = ht_library_sound HT_PRIME_FIELDS HT_PRIME_DECODE;;
let HT_JORDAN_SOUND = ht_library_sound HT_JORDAN_FIELDS HT_JORDAN_DECODE;;
