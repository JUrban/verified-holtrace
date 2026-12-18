(* The remaining contract ranges only over records without a case proof.
   Each case adds its static memory conditions to the call theorem. *)
needs "../../proof/typed_companion.ml";;
needs "../../proof/typed_subset.ml";;

let ht_td_remaining = new_definition
 `ht_td_remaining covered a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    !u input c xs more watch ds tys tms db labels req s.
    ~MEM (val c) covered /\
    ht_td_arrived a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_reduce cases =
  let base = SPEC_ALL HT_TD_CONDITIONAL in
  let pre,post = dest_imp(concl base) in
  let code,rest = dest_conj pre in
  let config,handlers = dest_conj rest in
  let args = snd(strip_comb(el 3 (snd(strip_comb handlers)))) in
  let shift = INST [`pc+114`,`pc:num`] in
  let calls = map (fun th -> shift(SPECL ht_td_call_args th)) cases in
  let conds = map (conjuncts o fst o dest_imp o concl) calls in
  let tags = map (fun cs -> rand(el 3 cs)) conds in
  let spaces = map (el 2) conds in
  let unresolved = list_mk_comb(`ht_td_remaining`,mk_list(tags,`:num`)::args) in
  let spec = list_mk_forall(ht_td_args,
    mk_imp(list_mk_conj([code;config] @ spaces @ [unresolved]),post)) in
  prove(spec,
    REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
    MATCH_MP_TAC base THEN ASM_REWRITE_TAC[ht_td_handlers] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC (striplist dest_pair ht_td_st @ [`input:byte list`;`u:int64`] @ tl(tl ht_td_row) @
      [`watch:bool`;`s:x86state`]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN (last(conjuncts(fst(dest_imp(concl(hd calls)))))) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ht_td_arrived];ALL_TAC] THEN
    EVERY (map (fun h ->
      ASM_CASES_TAC (el 3 (conjuncts(fst(dest_imp(concl h))))) THENL
       [MATCH_MP_TAC h THEN ASM_REWRITE_TAC[];ALL_TAC]) calls) THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC (SPECL (snd(chop_list (length ht_td_args) ht_td_call_args))
      (GEN_REWRITE_RULE I [ht_td_remaining] h))) THEN
    ASM_REWRITE_TAC[MEM]);;

let HT_TD_REDUCED = ht_td_reduce [HT_TD_A_CASE;HT_TD_B_CASE;HT_TD_D_CASE];;
