(* The loop checks each old variable, including duplicate sources. *)
needs "../outer-proof/opaque_guard.ml";;

let ht_og_accept = new_definition
 `ht_og_accept pc k prop s <=>
    read RIP s = word(pc+1010) \/ read RIP s = word(pc+k) /\ prop`;;

let ht_og_more = new_definition
 `ht_og_more pc p n prop s <=>
    ht_og_accept pc 871 (ht_og_cursor p n s /\ prop) s`;;

let ht_og_ident_spec =
 `!pc ctx i p n prop.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+962) /\ read RBX s = ctx /\ read RAX s = i /\
          ht_og_cursor p n s /\ (ht_og_is_user ctx i s ==> prop))
     (ht_og_more pc p n prop) ht_og_saved`;;

let ht_og_source_spec =
 `!pc ctx tms i tm p n. ht_slot tms i tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+902) /\ read RBX s = ctx /\ read RAX s = word i /\
          ht_og_cursor p n s /\ ht_og_ready ctx tms s)
     (ht_og_more pc p n (ht_user_var tm)) ht_og_saved`;;

let ht_og_sources_spec =
 `!il pc ctx tms p. 2 * LENGTH il < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+871) /\ read RBX s = ctx /\
          ht_og_cursor p (word(2 * LENGTH il)) s /\ ht_og_ready ctx tms s /\ ht_sb_input tms p il s)
     (ht_og_accept pc 1017 (ALL (\q. ht_user_var (SND q)) il)) ht_og_saved`;;

let ht_og_step name =
  X_GEN_TAC name THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> let save = MATCH_MP HT_OG_SAVED th in
     ASSUME_TAC save THEN STRIP_ASSUME_TAC (REWRITE_RULE[ht_og_saved;ht_claim_regs] save)));;

let ht_og_join mid =
  MATCH_MP_TAC HT_OG_JOIN THEN EXISTS_TAC mid THEN ASM_REWRITE_TAC[];;

let ht_og_now = MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES));;

let HT_OG_IDENT = prove
 (ht_og_ident_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let k = `ht_ex_read ctx 64 i s` in
  let c = `word_zx (ht_ex_read ctx 0 (word_ushr (ht_ex_read ctx 64 i s) 31) s):byte` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;
    `read (memory :> bytes64 (word_add ctx (word 64))) s`;`read (memory :> bytes64 ctx) s`;
    `i:int64`;k;c;`p:int64`;`n:int64`] HT_OG_VAR) THENL
   [ASM_REWRITE_TAC[HT_OG_BYTE;ht_ex_read;WORD_ADD_0];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ASSUME_TAC o MATCH_MP HT_OG_SAVED)) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[ht_og_more;ht_og_accept] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_og_is_user]) THEN ASM_MESON_TAC[]);;

let HT_OG_SOURCE = prove
 (ht_og_source_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if fst(strip_comb(concl th)) = `ht_og_ready`
    then STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_ready] th) else failwith "ready") THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_MESON_TAC[ht_slot;LT_TRANS];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`read (memory :> bytes64 (word_add ctx (word 120))) s`;
    `word i:int64`;`ht_og_slot ctx i s`;`p:int64`;`n:int64`] HT_OG_SLOT) THENL
   [ASM_REWRITE_TAC[ht_og_slot];ALL_TAC] THEN ht_og_step `u:x86state` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`word_ushr (ht_og_slot ctx i s) 32`;
    `p:int64`;`n:int64`;`ht_user_var tm`] HT_OG_IDENT) THENL
   [FIRST_ASSUM(fun h -> FIRST_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MP (SPECL [`i:num`;`tm:term`] th) h))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[bytes_loaded;ht_og_is_user;ht_ex_read;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_og_is_user;ht_ex_read;READ_COMPONENT_COMPOSE];
    GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_REWRITE_TAC[] THEN ht_og_join `u:x86state`]);;

let HT_OG_SAME = prove
 (`!pc ctx tms s t. bytes_loaded s (word pc) ht_opaquegate_mc /\
    read RBX s = ctx /\ ht_og_ready ctx tms s /\ ht_og_saved s t
    ==> bytes_loaded t (word pc) ht_opaquegate_mc /\
        read RBX t = ctx /\ ht_og_ready ctx tms t`,
  REWRITE_TAC[ht_og_saved;ht_claim_regs;bytes_loaded;ht_og_ready;ht_og_is_user;
              ht_og_slot;ht_ex_read;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[]);;

let HT_OG_INPUT = prove
 (`!il tms p s t. ht_sb_input tms p il s /\ ht_og_saved s t ==> ht_sb_input tms p il t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_sb_input;ht_og_saved;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i:num`;`j:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_og_saved]]);;

let ht_og_same mid =
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`tms:term list`;`s:x86state`;mid] HT_OG_SAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC];;

let HT_OG_SOURCES = prove
 (ht_og_sources_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ht_sb_input;ALL] THEN
    DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPEC `pc:num` HT_OG_DONE) THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_og_cursor;MULT_CLAUSES]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN ASM_SIMP_TAC[ht_og_accept;HT_OG_SAVED];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`LENGTH(t:(term#term)list)`;`word i:int64`] HT_OG_NEXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_og_step `u:x86state` THEN ht_og_same `u:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`tms:term list`;`i:num`;`SND(h:term#term)`;
     `word_add p (word 16):int64`;`word(2*LENGTH(t:(term#term)list)):int64`] HT_OG_SOURCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_og_saved s v` ASSUME_TAC THENL [ht_og_join `u:x86state`;ALL_TAC] THEN
  REWRITE_TAC[ht_og_more;ht_og_accept] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [ht_og_now THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_og_same `v:x86state` THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`pc:num`;`ctx:int64`;`tms:term list`;`word_add p (word 16):int64`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OG_INPUT THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[ht_og_accept] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ht_og_now THEN ASM_REWRITE_TAC[] THEN ht_og_join `v:x86state`]);;
