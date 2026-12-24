(* The last exact library match before the first X of segment one.
   Translate the independent HOL Light statement and check its encoding. *)
needs "../../proof/outer_semantic.ml";;

let ht_exists_unique_goal = new_definition
 (let tm = `!P:A->bool. (?!x. P x) <=> (?x. P x /\ !y. P y ==> (y = x))` in
  if dest_thm EXISTS_UNIQUE <> ([],tm) then failwith "unexpected EXISTS_UNIQUE";
  mk_eq(`ht_exists_unique_goal:term`,ht_core_term tm));;

let ht_exists_unique_target = new_definition
 `ht_exists_unique_target =
   (ht_expected_term ht_exists_unique_goal,MAP ht_declaration_pin (REVERSE ht_prex_history))`;;

let HT_EXISTS_UNIQUE_GOAL = prove
 (`ht_wt ht_exists_unique_goal /\ typeof ht_exists_unique_goal = Bool /\
   ht_in_scope ht_prex_history ht_exists_unique_goal`,
  REWRITE_TAC[ht_exists_unique_goal;ht_prex_history] THEN CONV_TAC ht_core_compute);;

let HT_EXISTS_UNIQUE_TARGET =
  let th = REWRITE_CONV [ht_exists_unique_target;ht_prex_history;ht_core_history;ht_exists_unique_goal;
                         REVERSE;APPEND;MAP;ht_declaration_pin] `ht_exists_unique_target` in
  TRANS th (ht_core_compute (rand(concl th)));;

let HT_EXISTS_UNIQUE_SEMANTIC = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_exists_unique_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_prex_history,[],ht_exists_unique_goal) /\
        ht_history ht_prex_history /\ ht_proves ht_prex_history [] ht_exists_unique_goal /\
        ([] |- ht_delta (ht_interpret ht_prex_history) ht_exists_unique_goal) /\
        ([] |= ht_delta (ht_interpret ht_prex_history) ht_exists_unique_goal)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_exists_unique_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_prex_history`;`ht_exists_unique_goal`]) HT_OUTER_SEMANTIC) THEN
  ASM_REWRITE_TAC[HT_PREX_HISTORY]);;

let () =
  if ht_fixture "../../tests/exists-unique.tokens" <> ht_pinned_text HT_EXISTS_UNIQUE_TARGET then
    failwith "incorrect EXISTS_UNIQUE history or statement";;
