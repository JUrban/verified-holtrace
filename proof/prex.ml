(* The unmodified first Fermat segment through its last line before X.
   It has no export records. Pin the exact last sequent independently.
   No Fermat theorem or trace is used to construct the history. *)
needs "../../proof/outer_machine.ml";;

let ht_prex_history = new_definition
 (let l,r = dest_eq(concl _FALSITY_) in
  if hyp _FALSITY_ <> [] || l <> `_FALSITY_` || r <> `F`
  then failwith "unexpected falsity definition";
  let entry = mk_pair(mk_string(fst(dest_const l)),ht_core_term r) in
  mk_eq(`ht_prex_history:(string#term)list`,mk_cons entry `ht_core_history`));;

let ht_prex_goal = new_definition
 (mk_eq(`ht_prex_goal:term`,ht_core_term `(!p:bool. p ==> p) <=> (!p:bool. p ==> p)`));;

let ht_prex_target = new_definition
 `ht_prex_target =
   (ht_expected_term ht_prex_goal,MAP ht_declaration_pin (REVERSE ht_prex_history))`;;

let ht_prex_compute tm =
  let th = REWRITE_CONV[ht_prex_history;ht_prex_goal] tm in
  TRANS th (ht_core_compute (rand(concl th)));;

let HT_PREX_HISTORY = EQT_ELIM(ht_prex_compute `ht_history ht_prex_history`);;

let HT_PREX_GOAL = EQT_ELIM(ht_prex_compute
 `ht_wt ht_prex_goal /\ typeof ht_prex_goal = Bool /\ ht_in_scope ht_prex_history ht_prex_goal`);;

let HT_PREX_TARGET =
  let th = REWRITE_CONV [ht_prex_target;ht_prex_history;ht_core_history;ht_prex_goal;
                         REVERSE;APPEND;MAP;ht_declaration_pin] `ht_prex_target` in
  TRANS th (ht_core_compute (rand(concl th)));;

let HT_PREX_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_prex_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_prex_history,[],ht_prex_goal) /\
        ht_history ht_prex_history /\ ht_proves ht_prex_history [] ht_prex_goal))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_prex_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_prex_history`;`ht_prex_goal`]) HT_OUTER_MACHINE) THEN
  ASM_REWRITE_TAC[HT_PREX_HISTORY]);;

let () =
  if ht_fixture "../../tests/prex.tokens" <> ht_pinned_text HT_PREX_TARGET then
    failwith "incorrect pre-X history or statement";;
