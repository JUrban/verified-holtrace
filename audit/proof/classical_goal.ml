(* The native requests name no axiom. Check the full typed terms.
   Reflect target statements separately, before reading any trace. *)
needs "../../proof/axiom_policy.ml";;

let ht_middle_goal = new_definition
 (let tm = `!t. t \/ ~t` in
  if dest_thm EXCLUDED_MIDDLE <> ([],tm) then failwith "unexpected EXCLUDED_MIDDLE";
  mk_eq(`ht_middle_goal:term`,ht_core_term tm));;

let ht_pair_goal = new_definition
 (let tm = `?x. ?(a:A) (b:B). x = mk_pair a b` in
  if dest_thm PAIR_EXISTS_THM <> ([],tm) then failwith "unexpected PAIR_EXISTS_THM";
  mk_eq(`ht_pair_goal:term`,ht_core_term tm));;

let ht_mk_pair_rhs = new_definition
 (let th = find (fun t -> fst(dest_const(lhs(concl t))) = "mk_pair") (definitions()) in
  let rhs = `\(x:A) (y:B) a b. (a = x) /\ (b = y)` in
  if hyp th <> [] || rand(concl th) <> rhs then failwith "unexpected definition of mk_pair";
  mk_eq(`ht_mk_pair_rhs:term`,ht_core_term rhs));;

let ht_middle_plan = new_definition
 `ht_middle_plan = MAP ht_fp_exact ht_core_history`;;

let ht_pair_plan = new_definition
 `ht_pair_plan = APPEND [("mk_pair",SOME ht_mk_pair_rhs);("I",NONE);("COND",NONE)] ht_middle_plan`;;

let HT_PAIR_EXTRACT = prove
 (`ht_fp_extract ht_pair_plan = CONS ("mk_pair",ht_mk_pair_rhs) ht_core_history`,
  REWRITE_TAC[ht_pair_plan;APPEND;ht_fp_extract;ht_fp_retain;ht_middle_plan;HT_FP_EXTRACT]);;

let HT_MIDDLE_GOAL = prove
 (`ht_history (ht_fp_extract ht_middle_plan) /\ ht_in_scope (ht_fp_extract ht_middle_plan) ht_middle_goal /\
   ht_wt ht_middle_goal /\ typeof ht_middle_goal = Bool /\
   (!p. ht_classical p ==> ht_foundational (ht_fp_extract ht_middle_plan) p)`,
  REWRITE_TAC[ht_middle_plan;HT_FP_EXTRACT;HT_CORE_HISTORY;MATCH_MP HT_CLASSICAL HT_MONO_INCLUDES] THEN
  REWRITE_TAC[ht_middle_goal] THEN CONV_TAC ht_core_compute);;

let HT_PAIR_GOAL = prove
 (`ht_history (ht_fp_extract ht_pair_plan) /\ ht_in_scope (ht_fp_extract ht_pair_plan) ht_pair_goal /\
   ht_wt ht_pair_goal /\ typeof ht_pair_goal = Bool /\
   (!p. ht_classical p ==> ht_foundational (ht_fp_extract ht_pair_plan) p)`,
  REWRITE_TAC[HT_PAIR_EXTRACT] THEN
  SUBGOAL_THEN `ht_history (CONS ("mk_pair",ht_mk_pair_rhs) ht_core_history)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_mk_pair_rhs] THEN CONV_TAC ht_core_compute;ALL_TAC] THEN
  SUBGOAL_THEN `ht_includes (CONS ("mk_pair",ht_mk_pair_rhs) ht_core_history) ht_mono_basis`
    (fun h -> REWRITE_TAC[MATCH_MP HT_CLASSICAL h]) THENL
   [MP_TAC HT_MONO_INCLUDES THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_history;ht_intro]) THEN
    REWRITE_TAC[ht_includes] THEN ASM_MESON_TAC[HT_OLD_ORIGIN];
    REWRITE_TAC[ht_pair_goal;ht_mk_pair_rhs] THEN CONV_TAC ht_core_compute]);;

let ht_classical_words = new_definition
 `ht_classical_words = MAP ht_expected_term [ht_eta_prop;ht_select_prop]`;;

let ht_middle_target = new_definition
 `ht_middle_target =
    (ht_expected_term ht_middle_goal,MAP ht_fp_row (REVERSE ht_middle_plan))`;;

let ht_pair_target = new_definition
 `ht_pair_target =
    (ht_expected_term ht_pair_goal,MAP ht_fp_row (REVERSE ht_pair_plan))`;;

let ht_classical_compute t =
  let th = REWRITE_CONV [ht_middle_target;ht_pair_target;ht_classical_words;ht_eta_prop;ht_select_prop;
    ht_middle_goal;ht_pair_goal;ht_mk_pair_rhs;ht_pair_plan;ht_middle_plan;ht_core_history;
    REVERSE;APPEND;MAP;ht_fp_row;ht_fp_format;ht_fp_exact;ht_declaration_pin] t in
  TRANS th (ht_core_compute (rand(concl th)));;

let HT_MIDDLE_TARGET = ht_classical_compute `ht_middle_target`;;
let HT_PAIR_TARGET = ht_classical_compute `ht_pair_target`;;
let HT_CLASSICAL_WORDS = ht_classical_compute `ht_classical_words`;;

let ht_classical_text =
  let vector tm = String.concat " " (map (string_of_int o dest_small_numeral) (dest_list tm)) in
  String.concat "\n" (map vector (dest_list(rand(concl HT_CLASSICAL_WORDS)))) ^ "\n";;

let () =
  List.iter (fun (name,text) ->
    if ht_fixture ("../../tests/" ^ name ^ ".tokens") <> text then
      failwith ("incorrect statement or context for " ^ name))
    ["excluded-middle",ht_pinned_text HT_MIDDLE_TARGET;
     "pair-exists",ht_pinned_text HT_PAIR_TARGET;
     "classical",ht_classical_text];;
