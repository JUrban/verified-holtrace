(* The probe is permitted to return any valid declaration. To relate
   that declaration to the new claim require the two key equalities. *)
needs "../../proof/flex_code.ml";;
needs "../outer-proof/opaque_guard.ml";;

let ht_fx_lookup = new_definition
 `ht_fx_lookup ctx ptr nc env tms names types nodes s <=>
    ht_codes names /\ ht_codes nodes /\ (!i name. names i name ==> i <= nc) /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = ptr /\
    ht_od_table ptr nc env tms s /\ ht_od_graph ctx names types nodes s /\
    (!i t. ht_slot tms i t ==> nodes (val(word_ushr (ht_og_slot ctx i s) 32)) t)`;;

let ht_fx_lookup_spec =
 `!pc stack ra ctx ptr nc env tms names types nodes j name x rhs.
    names (val j) name /\ nodes (val x) rhs ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_flex_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc+129) /\ read R14 s = j /\ read R8 s = x /\
          ht_fx_lookup ctx ptr nc env tms names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_origin env name = SOME rhs))
     ht_dh_post`;;

let HT_FX_LOOKUP = prove
 (ht_fx_lookup_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_fx_lookup;ht_dh_post;ht_claim_regs] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ABBREV_TAC `u = read (memory :> bytes64 (ht_cell ptr (val(j:int64)))) s` THEN
  SUBGOAL_THEN `ht_od_record env tms u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_MESON_TAC[ht_od_table];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`ptr:int64`;`stack:int64`;`ra:int64`;`j:int64`;`u:int64`]
    HT_FX_PROBE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_FX_SAVE)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ht_od_record](ASSUME `ht_od_record env tms u`)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `other:string`
    (X_CHOOSE_THEN `body:term` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(names:num->string->bool) (val(ht_od_suffix ctx (ht_od_left ctx (ht_og_slot ctx i s) s) s)) other /\
        (nodes:num->term->bool) (val(ht_lo31 (ht_ex_read ctx 64 (word_ushr (ht_og_slot ctx i s) 32) s))) body` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_FX_KEYS THEN EXISTS_TAC `types:num->type->bool` THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  let outer = `ht_ex_read ctx 64 (word_ushr (ht_og_slot ctx i s) 32) s` in
  let inner = vsubst[outer,`z:int64`] `ht_ex_read ctx 64 (ht_hi31 z) s` in
  let k = vsubst[inner,`z:int64`] `ht_ex_read ctx 64 (ht_lo31 z) s` in
  let w = vsubst[k,`z:int64`] `ht_ex_read ctx 0 (word_ushr z 31) s` in
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`read (memory :> bytes64 (word_add ctx (word 120))) s`;
    `stack:int64`;`ra:int64`;`i:num`;`ht_og_slot ctx i s`;
    `read (memory :> bytes64 (word_add ctx (word 64))) s`;`read (memory :> bytes64 ctx) s`;
    outer;inner;k;w;`x:int64`;`j:int64`] HT_FX_RAW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_ex_read;ht_og_slot;WORD_ADD_0;bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_dh_post;ht_claim_regs] o MATCH_MP HT_FX_SAVE)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `name:string = other /\ rhs:term = body` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_FX_EQUAL THEN MAP_EVERY EXISTS_TAC
     [`names:num->string->bool`;`nodes:num->term->bool`;`val(j:int64)`;`val(x:int64)`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_od_suffix;ht_od_left]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT (FIRST_X_ASSUM (fun h ->
      CHANGED_TAC (RULE_ASSUM_TAC (REWRITE_RULE[h])))) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;
