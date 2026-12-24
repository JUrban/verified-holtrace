(* The target uses !, ?, ==> and their dependencies T and /\.
   The four later definitions may be used in the proof but are
   unnecessary for identifying the expanded statement. *)
needs "../../proof/outer_semantic.ml";;
needs "../../proof/hash_mask.ml";;
needs "../../proof/expansion_slice.ml";;

let ht_mono_basis = new_definition
 (let first,_ = chop_list 5 ht_core_entries in
  mk_eq(`ht_mono_basis:(string#term)list`,mk_list(rev first,`:string#term`)));;

let HT_MONO_BASIS = prove
 (`ht_history ht_mono_basis /\ ht_in_scope ht_mono_basis ht_core_goal`,
  REWRITE_TAC[ht_mono_basis] THEN CONV_TAC ht_core_compute);;

let HT_MONO_INCLUDES = prove
 (`ht_includes ht_core_history ht_mono_basis`,
  let _,last = chop_list 5 ht_core_entries in
  let th = SPECL [mk_list(rev last,`:string#term`);`ht_mono_basis`] HT_INCLUDES_SUFFIX in
  MP_TAC th THEN REWRITE_TAC[ht_mono_basis;ht_core_history;APPEND;
    REWRITE_RULE[ht_core_history] HT_CORE_HISTORY]);;

let HT_MONO_SLICE = prove
 (`!bs full. ht_includes full ht_mono_basis /\
    ht_opaque_check bs = SOME(full,[],ht_core_goal) ==>
    ([] |- ht_delta (ht_interpret ht_mono_basis) ht_core_goal) /\
    ([] |= ht_delta (ht_interpret ht_mono_basis) ht_core_goal)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SLICE_CHECK THEN
  MAP_EVERY EXISTS_TAC [`bs:num list`;`full:(string#term)list`] THEN
  ASM_REWRITE_TAC[HT_MONO_BASIS]);;

let HT_MONO_BASIS_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_core_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_core_history,[],ht_core_goal) /\
        ht_history ht_core_history /\ ht_proves ht_core_history [] ht_core_goal /\
        ([] |- ht_delta (ht_interpret ht_mono_basis) ht_core_goal) /\
        ([] |= ht_delta (ht_interpret ht_mono_basis) ht_core_goal)))`,
  let th = MATCH_MP (SPECL [`ht_mono_basis`;`ht_core_history`] HT_SLICE_EQ)
    (CONJ (CONJUNCT1 HT_MONO_BASIS) (CONJ HT_CORE_HISTORY HT_MONO_INCLUDES)) in
  let eq = MATCH_MP (SPEC `ht_core_goal` th) (CONJUNCT2 HT_MONO_BASIS) in
  MATCH_ACCEPT_TAC (REWRITE_RULE[eq] HT_MONO_SEMANTIC));;
