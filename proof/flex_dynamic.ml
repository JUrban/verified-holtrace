(* The zero-length descriptor branch. The introduction checks a new
   body, whereas the t record must match the existing declaration. *)
needs "../../proof/flex_site.ml";;

let ht_fx_valid = new_definition
 `ht_fx_valid intro env name tm <=>
    ?rhs. tm = (Var (if intro then ht_user name else ht_const name) (typeof rhs) === rhs) /\
          (if intro then ht_sealed rhs [] /\
             ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs)
           else ht_origin env name = SOME rhs)`;;

let ht_fx_dynamic_spec =
 `!intro pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms name.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\ i < 2 EXP 64 ==>
    ensures x86
     (\s. ht_fx_site pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s /\
          read RSP s = stack /\ read RIP s = word(pc + (if intro then 68 else 13)) /\
          read RAX s = word i /\ read RSI s = word_add pin (word(if intro then 16 else 32)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_fx_valid intro env name tm))
     (ht_visit_post stack)`;;

let ht_fx_args =
 [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`pin:int64`;`p:int64`;`xs:byte list`;
  `i:num`;`tm:term`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`;`ptr:int64`;`nc:num`;
  `env:(string#term)list`;`tms:term list`];;

let ht_fx_read t =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_fx_data] o
    MATCH_MP (SPECL (ht_fx_args @ [t]) HT_FX_READ));;

let ht_fx_move t u =
  MP_TAC(SPECL (ht_fx_args @ [t;u]) HT_FX_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN ht_fx_read u;;

let ht_fx_post t u =
  SUBGOAL_THEN (vsubst[u,`u:x86state`] `ht_visit_post stack s u`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[];ALL_TAC];;

let HT_FX_NAMESPACE = prove
 (`!intro. word_zx (word(if intro then 118 else 99):int64):byte =
            word(ht_ascii (if intro then HD "v" else HD "c"))`,
  GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[HD;ht_ascii;ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HT_FX_DYNAMIC = prove
 (ht_fx_dynamic_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_fx_read `s:x86state` THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`ctx:int64`;`stack:int64`;`pin:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) s`;`word i:int64`;`ht_og_slot ctx i s`;
    `nb:int64`;`mb:int64`;`p:int64`;`word(LENGTH(xs:byte list)):int64`] HT_FX_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[ht_og_slot;VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_FX_SMALL))) THEN
  ht_fx_move `s:x86state` `t:x86state` THEN
  MP_TAC(SPECL [`pc+255`;`word_sub stack (word 8):int64`;
    `word(pc + (if intro then 105 else 50)):int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `p:int64`;`xs:byte list`;`name:string`;`if intro then HD "v" else HD "c"`;
    `word(if intro then 118 else 99):int64`;`ht_og_slot ctx i s`;`tm:term`] HT_DEFEQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_FX_NAMESPACE];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (ASSUME_TAC o REWRITE_RULE[WORD_RULE `word_add (word_sub s a) a:int64 = s`]) (LABEL_TAC "eq")))
    (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_FX_NO_WRITE))) THEN
  ht_fx_move `t:x86state` `u:x86state` THEN ht_fx_post `t:x86state` `u:x86state` THEN
  HT_CHAIN_TAC(SPECL [`intro:bool`;`pc:num`;`ctx:int64`;`stack:int64`;`ra:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`read RAX u`] HT_FX_RESUME) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jump")
    (fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_FX_RESUME_KEEP h))) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_FX_NO_WRITE)) THEN
  ht_fx_move `u:x86state` `v:x86state` THEN ht_fx_post `u:x86state` `v:x86state` THEN
  REMOVE_THEN "jump" MP_TAC THEN COND_CASES_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "eq" MP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `intro:bool` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`pc+486`;`stack:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
      `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `read RCX u`;`read R8 u`;`rhs:term`;`ra:int64`] HT_SEAL_SUBROUTINE);
    MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`ptr:int64`;`nc:num`;
      `env:(string#term)list`;`tms:term list`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`read R14 u`;`name:string`;
      `read R8 u`;`rhs:term`] HT_FX_LOOKUP)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC]) THEN
  X_GEN_TAC `z:x86state` THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result") ASSUME_TAC);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "result")
      (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_FX_NO_WRITE)))] THEN
  ht_fx_post `v:x86state` `z:x86state` THEN REMOVE_THEN "result" STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN REWRITE_TAC[ht_fx_valid] THEN EXISTS_TAC `rhs:term` THEN
  ASM_REWRITE_TAC[ht_user;ht_const]);;
