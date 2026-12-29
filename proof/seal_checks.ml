(* The failed-search exit is always safe. On the other branch we
   identify the exact task from the two injective dictionaries. *)
needs "../../proof/seal_tasks.ml";;
needs "../outer-proof/opaque_guard.ml";;

let HT_SEAL_CODES = prove
 (`!nb tb mb names types nodes s. ht_goal_graph nb tb mb names types nodes s ==>
      ht_codes types /\ ht_codes nodes /\
      (!i a. types i a ==> i < 2 EXP 32) /\ (!i x. nodes i x ==> i < 2 EXP 32)`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];ASM_MESON_TAC[ht_graph];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH(ks:int64 list)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HT_GRAPH_BOUND];ASM_ARITH_TAC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH(ts:int64 list)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HT_GRAPH_BOUND];ASM_ARITH_TAC]]);;

let ht_seal_ro_after prev next =
  let saved = list_mk_comb(`ht_poly_saved`,[prev;next]) in
  let state st = list_mk_comb(`ht_seal_state`,ht_seal_params @ ht_seal_lists @ [st]) in
  let h = ASSUME saved in
  ASSUME_TAC(MATCH_MP HT_SEAL_CONTINUE (CONJ (ASSUME(state prev)) h)) THEN
  ASSUME_TAC(SPEC `stack:int64` (MATCH_MP HT_POLY_SAVED h)) THEN
  ASSUME_TAC(find (fun t -> rator(lhand(concl t)) = `read RBP`) (CONJUNCTS(REWRITE_RULE[ht_poly_saved] h)));;

let ht_seal_ro_step prev next =
  X_GEN_TAC next THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ASSUME_TAC o MATCH_MP HT_SEAL_SAVE)) THEN ht_seal_ro_after prev next;;

let ht_seal_join left mid right =
  ASSUME_TAC (MATCH_MP HT_POLY_JOIN (CONJ
    (ASSUME(list_mk_comb(`ht_poly_keep`,[`stack:int64`;left;mid])))
    (ASSUME(list_mk_comb(`ht_poly_keep`,[`stack:int64`;mid;right])))));;

let ht_seal_cover_var_spec =
 `!pc stack nb tb mb names types nodes fuel bound marks todo i y.
    ht_seal_done pc stack nb tb mb names types nodes fuel bound /\
    ht_jobs_work todo <= bound /\ types (val i) (Tyvar y) ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+147) /\
          read RAX s = ht_seal_word (word 1) i)
     (ht_seal_post pc (MEM (HCover (Tyvar y)) marks /\ ht_seal_ok marks todo))
     (ht_poly_keep stack)`;;

let HT_SEAL_COVER_VAR = prove
 (ht_seal_cover_var_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "done" o REWRITE_RULE[ht_seal_done])
      STRIP_ASSUME_TAC) THEN ht_seal_start THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_CODES) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ht_visit_area stack`;`LENGTH(marks:ht_seal_job list)`;
     `ht_seal_word (word 1) i`] HT_SEAL_COVER) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_seal_ro_step `s:x86state` `t:x86state` THEN
  ht_seal_facts (hd ht_seal_lists) (last ht_seal_lists) `t:x86state` THEN
  MP_TAC(SPECL [`marks:ht_seal_job list`;`pc:num`;`types:num->type->bool`;`nodes:num->term->bool`;
      `read memory t`;`T`;`ht_visit_area stack`;`ht_seal_word (word 1) i`;`HCover (Tyvar y)`]
    HT_SEAL_FIND) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `val(i:int64) < 2 EXP 32` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[HT_SEAL_AREA;HT_SEAL_UNPACK;ht_seal_ref;VAL_WORD_1;ARITH];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ht_seal_ro_after `t:x86state` `u:x86state` THEN
  ht_seal_join `s:x86state` `t:x86state` `u:x86state` THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_seal_bad;ALL_TAC] THEN
  ht_seal_facts (hd ht_seal_lists) (last ht_seal_lists) `u:x86state` THEN
  HT_CHAIN_TAC(SPEC `pc:num` HT_SEAL_FOUND) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_seal_ro_step `u:x86state` `v:x86state` THEN
  ht_seal_join `s:x86state` `u:x86state` `v:x86state` THEN
  REMOVE_THEN "done" (HT_CHAIN_TAC o SPECL ht_seal_lists) THENL
   [ASM_REWRITE_TAC[];ht_seal_lift `v:x86state`]);;

let HT_SEAL_USER_BYTE = prove
 (`!nb tb mb names types nodes s x v ty.
    ht_goal_graph nb tb mb names types nodes s /\
    names (val(word_ushr (x:int64) 31)) v /\ ht_user_var (Var v ty) ==>
    read (memory :> bytes8 (ht_key_addr nb (word_ushr x 31))) s = word 118`,
  REWRITE_TAC[ht_goal_graph;HT_USER_VAR;ht_user;HT_OG_BYTE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_namekey names
     (read (memory :> bytes64 (ht_key_addr nb (word_ushr x 31))) s) v` MP_TAC THENL
   [MATCH_MP_TAC HT_GRAPH_FETCH THEN MAP_EVERY EXISTS_TAC
      [`ns:int64 list`;`word_ushr (x:int64) 31`;`nb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_namekey;CONS_11] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[HT_EX_CHAR] THEN REWRITE_TAC[GSYM (ASSUME `HD "v" = c`);HD;ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV]);;

let ht_seal_bound_spec =
 `!pc stack nb tb mb names types nodes fuel marks todo i x v ty.
    nodes (val i) (Var v ty) /\ names (val(word_ushr x 31)) v ==>
    ensures x86
     (\s. ht_seal_state pc stack nb tb mb names types nodes marks todo s /\
          read RBP s = fuel /\ read RIP s = word(pc+205) /\ read R8 s = i /\ read R10 s = x)
     (\s. read RIP s = word(pc+408) \/
          read RIP s = word(pc+258) /\ read R10 s = x /\
          (ht_user_var (Var v ty) ==> MEM (HScope (Var v ty)) todo))
     ht_poly_saved`;;

let HT_SEAL_BOUND = prove
 (ht_seal_bound_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_seal_start THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_CODES) THEN
  let c = `read (memory :> bytes8 (ht_key_addr nb (word_ushr x 31))) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`nb:int64`;`ht_visit_area stack`;`i:int64`;`x:int64`;
                      `LENGTH(todo:ht_seal_job list)`;c] HT_SEAL_NAME) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
     (ASSUME_TAC o MATCH_MP HT_SEAL_SAVE)) THEN
  ht_seal_ro_after `s:x86state` `t:x86state` THEN
  COND_CASES_TAC THEN DISCH_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (fun th -> if is_neg(concl th) then MP_TAC th else failwith "miss") THEN
    MATCH_MP_TAC (TAUT `a ==> (~a ==> b)`) THEN MATCH_MP_TAC HT_SEAL_USER_BYTE THEN
    MAP_EVERY EXISTS_TAC [`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`v:string`;`ty:type`] THEN ASM_REWRITE_TAC[]] THEN
  ht_seal_facts (hd ht_seal_lists) (last ht_seal_lists) `t:x86state` THEN
  MP_TAC(SPECL [`todo:ht_seal_job list`;`pc:num`;`types:num->type->bool`;`nodes:num->term->bool`;
      `read memory t`;`F`;`ht_visit_area stack`;`ht_seal_word (word 3) i`;`HScope (Var v ty)`]
    HT_SEAL_FIND) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `val(i:int64) < 2 EXP 32` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC (SPECL [`word 3:int64`;`i:int64`] HT_SEAL_UNPACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ARITH_TAC;STRIP_TAC] THEN
    ASM_REWRITE_TAC[ht_seal_ref;ht_seal_table];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_POLY_SAVE_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
