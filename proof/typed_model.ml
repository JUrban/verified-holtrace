(* The model claim is additional to the syntactic conclusion. The
   universe assumption is local to the semantic part of the result. *)
needs "../../proof/typed_assembly.ml";;
needs "../../proof/host_fermat.ml";;

let ht_flt_interpreted = new_definition
 `ht_flt_interpreted (u:ht_cosmos) i es <=>
   (?ops c. ht_realizes u i es ops c /\
            ht_models u (ht_valuations u ops c) (set_of_list ht_pflt_axioms) es /\
            (?d v. ht_valuations u ops c d v)) /\
   (!m d v. ht_models u m (set_of_list ht_pflt_axioms) es /\ m d v ==>
            ht_veval u d v [] (ht_plain_view ht_pflt_goal) = ht_bit u T)`;;

let HT_PFLT_INTERPRETED = prove
 (`!es. ht_pflt_result es ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
                      ht_flt_interpreted u i es`,
  REWRITE_TAC[ht_flt_interpreted] THEN MESON_TAC[HT_PFLT_VALID;HT_PFLT_MODEL]);;

let ht_model_return rule th =
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPECL
   [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] o MATCH_MP th) THEN
  REWRITE_TAC[hoare] THEN MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (ACCEPT_TAC o MATCH_MP rule);;

let HT_TYPED_MODEL_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_typed_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> hoare x86
      (ht_td_startup a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds) /\
                 (!(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
                                    ht_flt_interpreted u i (MAP ht_translate ds))))`,
  ht_model_return HT_PFLT_INTERPRETED HT_TYPED_MACHINE);;

let HT_TYPED_ARITH_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_typed_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> hoare x86
      (ht_td_startup a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds) /\
                 (!(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
                      (!n x y z:num.
                         3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
                         ==> ~(x EXP n + y EXP n = z EXP n)))))`,
  ht_model_return HT_FLT_CHECK_ARITH HT_TYPED_MACHINE);;
