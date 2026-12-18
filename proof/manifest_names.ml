(* The byte loop exits to the next row only upon a mismatch. *)
needs "../../proof/manifest_code.ml";;

let HT_MF_SNOC = prove
 (`!xs ys (x:byte) y. APPEND xs [x] = APPEND ys [y] <=> x = y /\ xs = ys`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC o AP_TERM `REVERSE:byte list->byte list`) THEN
    REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;CONS_11] THEN MESON_TAC[REVERSE_REVERSE];
    SIMP_TAC[]]);;

let ht_mf_frames = [ht_mf_inner;ht_mf_outer;ht_mf_fixed;ht_claim_regs];;

let ht_mf_preserve h = ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE ht_mf_frames h);;

let ht_mf_pass =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC ht_mf_frames;;

let ht_mf_differ_spec =
 `!n xs ys pc a b.
    LENGTH xs = n /\ LENGTH ys = n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc + (if n = 0 then 102 else 83)) /\
          read RAX s = a /\ read R14 s = b /\ read RCX s = word n /\
          ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+105) /\ ~(xs = ys))
     ht_mf_inner`;;

let HT_MF_DIFFER = prove
 (ht_mf_differ_spec,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures;NOT_SUC] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL [ht_mf_pass;ALL_TAC] THEN
  let split xs ts x =
    MP_TAC(ISPEC xs LIST_SNOC_EXISTS) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL;NOT_SUC];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN ts (X_CHOOSE_THEN x
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))) in
  split `xs:byte list` `us:byte list` `x:byte` THEN
  split `ys:byte list` `vs:byte list` `y:byte` THEN
  SUBGOAL_THEN `LENGTH(us:byte list) = n /\ LENGTH(vs:byte list) = n /\ n < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let look us a x =
    MP_TAC(SPECL [`n:num`;us;`s:x86state`;a;x] HT_ON_READ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] in
  look `us:byte list` `a:int64` `x:byte` THEN look `vs:byte list` `b:int64` `y:byte` THEN
  MP_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:byte`;`y:byte`;`n:num`] HT_MF_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 ht_mf_preserve ASSUME_TAC o MATCH_MP HT_MF_SCAN)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC;ht_mf_pass THEN ASM_REWRITE_TAC[HT_MF_SNOC]] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`us:byte list`;`vs:byte list`;`pc:num`;`a:int64`;`b:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ht_mf_pass THEN ASM_REWRITE_TAC[HT_MF_SNOC]);;
