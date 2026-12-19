(* Separate HOL process. Instantiate the shared control and store proofs
   with the typed driver, so their code assertions hold in the same state. *)
needs "../../proof/outer.ml";;
needs "../../proof/acover.ml";;
needs "../../proof/ordered.ml";;
needs "../../proof/ajoin.ml";;
needs "../../proof/opindex.ml";;
needs "../../proof/opfresh.ml";;
needs "../../proof/apins.ml";;
needs "../../proof/subset_names.ml";;
needs "../../proof/anames.ml";;
needs "../../proof/acheck.ml";;
needs "../../proof/tystamp.ml";;
needs "../../proof/ascheme.ml";;
needs "../../proof/atypes.ml";;
needs "../../proof/ainsert_code.ml";;
needs "../../proof/ainsert.ml";;
needs "../../proof/ainstall.ml";;
needs "../../proof/bijlookup.ml";;
needs "../../proof/bijuse.ml";;
needs "../../proof/bijapp.ml";;
needs "../../proof/bijcore_app.ml";;
needs "../../proof/bijcore.ml";;
needs "../../proof/bijlaw.ml";;
needs "../../proof/bijclaim_pred.ml";;
needs "../../proof/bijclaim.ml";;
needs "../../proof/dread.ml";;
needs "../../proof/bijselect.ml";;
needs "../../proof/bijpublish.ml";;
needs "../../proof/bijtheorem.ml";;
needs "../../proof/typed_goals.ml";;
needs "../../proof/typed_pins.ml";;
needs "../../proof/typed_program.ml";;
needs "../../proof/typed_drive.ml";;
needs "../../proof/typed_verify.ml";;
needs "../../proof/typed_entry.ml";;
needs "../../proof/typed_seed.ml";;
needs "../../proof/typed_route.ml";;
needs "../../proof/typed_d.ml";;
needs "../../proof/typed_t.ml";;
needs "../../proof/typed_stack.ml";;
needs "../../proof/typed_b.ml";;
needs "../../proof/typed_a.ml";;
needs "../../proof/anchor_route.ml";;
needs "../../proof/anchor_compare.ml";;
needs "../../proof/anchor_finish.ml";;
needs "../../proof/type_store.ml";;
needs "../../proof/scheme_plain.ml";;
needs "../../proof/manifest_fresh.ml";;
needs "../../proof/defhead_equation.ml";;

needs "../../proof/typed_eof.ml";;
needs "../../proof/typed_reset.ml";;
needs "../../proof/typed_state.ml";;
needs "../../proof/typed_dispatch.ml";;
needs "../../proof/typed_vectors.ml";;
needs "../../proof/typed_post.ml";;
needs "../../proof/typed_memory.ml";;
needs "../../proof/typed_agree.ml";;
needs "../../proof/typed_ranges.ml";;
needs "../../proof/typed_axiom.ml";;
needs "../../proof/typed_instance.ml";;
needs "../../proof/typed_transition.ml";;
needs "../../proof/typed_companion.ml";;
needs "../../proof/typed_cases.ml";;
needs "../../proof/typed_normal.ml";;
needs "../../proof/typed_forward.ml";;
needs "../../proof/typed_pick.ml";;
needs "../../proof/typed_claim.ml";;
needs "../../proof/typed_define.ml";;
needs "../../proof/typed_c_enter.ml";;
needs "../../proof/typed_constant.ml";;
needs "../../proof/typed_cstate.ml";;

let HT_TD_IDENTICAL = prove
 (`ht_drive_mc = ht_typeddrive_mc`,
  REWRITE_TAC[ht_drive_mc;ht_typeddrive_mc]);;

let HT_TD_EOF_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_EOF_SITE;;
let HT_TD_SETUP = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_RUN_PREPARE;;
let HT_TD_RECORD_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_RECORDS;;
let HT_TD_GATE_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_GATE;;
let HT_TD_POST_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_POST_ACCEPT;;
let HT_TD_CHECKER = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_CONDITIONAL;;
let HT_TD_D_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_D_CASE;;
let HT_TD_B_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_B_CASE;;
let HT_TD_A_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_A_CASE;;
let HT_TD_LAW_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_LAW_CASE;;
let HT_TD_X_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_X_CASE;;
let HT_TD_DEF_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_DEF_CASE;;
let HT_TD_C_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_C_CASE;;
let HT_TD_USER_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_USER_CASE;;
let HT_TD_DECL_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_DECL_CASE;;
let HT_TD_CONST_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_CONST_CASE;;
let HT_TD_PARTIAL = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_REDUCED;;
let HT_TD_SINGLETON_MACHINE = REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_SINGLETON;;

(* Make the interface explicit. No arbitrary machine predicate or
   per-record transition assumption occurs at the call boundary. *)
let ht_task_layout = new_definition
 `ht_task_layout job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_a_space job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_b_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_d_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_law_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_x_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_def_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_user_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_decl_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_const_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors`;;

let HT_TASK_MACHINE = prove
 (`!job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_task_layout job a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> hoare x86
      (ht_task_startup job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_task_check job (MAP val bs) = SOME ds /\ ht_task_result job (MAP ht_translate ds)))`,
  GEN_TAC THEN REWRITE_TAC[ht_task_layout] THEN
  MATCH_ACCEPT_TAC (REWRITE_RULE[HT_TD_IDENTICAL] HT_TD_ALL_CASES));;

let ht_typed_layout = new_definition
 `ht_typed_layout = ht_task_layout ht_fermat_task`;;

let ht_td_startup = new_definition
 `ht_td_startup = ht_task_startup ht_fermat_task`;;

let HT_TYPED_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_typed_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> hoare x86
      (ht_td_startup a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_typed_layout;ht_td_startup] THEN
  DISCH_THEN(MP_TAC o SPECL [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] o
    MATCH_MP (SPEC `ht_fermat_task` HT_TASK_MACHINE)) THEN
  REWRITE_TAC[hoare] THEN MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN MESON_TAC[HT_TASK_FERMAT;HT_FLT_CHECK_PLAIN]);;

(* Independent representation lemmas for the projection experiment. *)
needs "../../proof/project_direct.ml";;
needs "../../proof/typed_libraries.ml";;

let HT_LIBRARY_MACHINE = prove
 (`!g t a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    (!raw ds. ht_task_check (ht_library_task g) raw = SOME ds /\
              ht_task_result (ht_library_task g) (MAP ht_translate ds)
              ==> ht_full_check ht_flt_policy raw = SOME(ds,[],g) /\
                  ht_library_result t (MAP ht_translate ds)) ==>
    ht_task_layout (ht_library_task g) a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> hoare x86
      (ht_task_startup (ht_library_task g) a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_full_check ht_flt_policy (MAP val bs) = SOME(ds,[],g) /\
                 ht_library_result t (MAP ht_translate ds)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] o
    MATCH_MP (SPEC `ht_library_task g` HT_TASK_MACHINE)) THEN
  REWRITE_TAC[hoare] THEN MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN ASM_MESON_TAC[]);;

let ht_library_instance g t sound =
  let base = SPECL [g;t] HT_LIBRARY_MACHINE in
  let args = fst(strip_forall(concl base)) in
  GENL args (MATCH_MP (SPECL args base) sound);;

let HT_PRIME_MACHINE = ht_library_instance `ht_prime_target` `ht_plain_prime` HT_PRIME_SOUND;;
let HT_JORDAN_MACHINE = ht_library_instance `ht_jordan_target` `ht_plain_jordan` HT_JORDAN_SOUND;;
