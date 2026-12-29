(* A witness can cite any earlier theorem. Both inputs to this call
   are absolute slots obtained from checked backward references. *)
needs "../outer-proof/equation.ml";;

let ht_witness_mc = define_assert_from_elf "ht_witness_mc" "../witness.o"
  [0x48;0x8b;0x8f;0xc8;0x00;0x00;0x00;0x4c;0x8b;0x04;0xf1;0x49;
   0x8d;0x40;0x01;0x48;0x39;0x44;0xf1;0x08;0x75;0x4f;0x4c;0x8b;
   0x8f;0xb8;0x00;0x00;0x00;0x48;0x8b;0x4f;0x78;0x4b;0x8b;0x04;
   0xc1;0x48;0x8b;0x04;0xc1;0x48;0x8b;0x14;0xd1;0x4c;0x8b;0x4f;
   0x40;0x48;0xc1;0xe8;0x20;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;
   0x49;0x8b;0x04;0x01;0x48;0x89;0xc1;0x48;0xc1;0xe9;0x3e;0x48;
   0x83;0xf9;0x02;0x75;0x18;0x48;0xc1;0xe8;0x1f;0x25;0xff;0xff;
   0xff;0x7f;0x48;0xc1;0xea;0x20;0x48;0x39;0xd0;0x75;0x06;0xb8;
   0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3];;

let HT_WITNESS_EXEC = X86_MK_EXEC_RULE ht_witness_mc;;

let ht_witness_frame = new_definition
 `ht_witness_frame = MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R8;R9] ,,
                     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_WITNESS_FRAME = prove
 (`!s t. ht_witness_frame s t ==> read memory t = read memory s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\ ht_claim_regs s t`,
  REWRITE_TAC[ht_witness_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_witness_test = new_definition
 `ht_witness_test start stop key pred <=>
    stop = word_add (word start:int64) (word 1) /\
    word_ushr key 62 = word 2 /\ ht_hi31 key = word_ushr pred 32`;;

let ht_witness_code_spec =
 `!pc stack ra ctx i j ends cells slots mb start stop pos packed key pred.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ start < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_witness_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RSI s = word i /\ read RDX s = word j /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          ht_boundary ends i s = word start /\ ht_boundary ends (SUC i) s = stop /\
          read (memory :> bytes64 (word_add slots (word(8*j)))) s = pred /\
          read (memory :> bytes64 (word_add cells (word(8*start)))) s = pos /\
          read (memory :> bytes64 (word_add slots (word(8*val pos)))) s = packed /\
          read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = key)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ht_witness_test start stop key pred then word 1 else word 0)
     ht_witness_frame`;;

let ht_witness_branch i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC cond THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_WITNESS_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_WITNESS_EXEC [i+1;i+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_witness_test]];;

let HT_WITNESS_CODE = prove
 (ht_witness_code_spec,
  REWRITE_TAC[ht_witness_frame;SOME_FLAGS;ht_boundary;ht_key_addr;
              ARITH_RULE `8*SUC i = 8*i+8`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word start:int64) = start /\ val(word i:int64) = i /\
                val(word j:int64) = j` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_WITNESS_EXEC (1--4) THEN
  ht_witness_branch 5 `stop:int64 = word_add (word start) (word 1)` THEN
  X86_STEPS_TAC HT_WITNESS_EXEC (6--18) THEN
  ht_witness_branch 19 `word_ushr (key:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_WITNESS_EXEC (20--23) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ht_lo31;GSYM ht_hi31]) THEN
  ht_witness_branch 24 `ht_hi31 key = word_ushr (pred:int64) 32` THEN
  X86_STEPS_TAC HT_WITNESS_EXEC [25;26] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_witness_test]);;

let HT_WITNESS_CLOSED = prove
 (`!start h. start + LENGTH (h:term list) + 1 < 2 EXP 64 /\
    word(start + LENGTH h + 1):int64 = word_add (word start) (word 1)
    ==> h = []`,
  REWRITE_TAC[GSYM ADD_ASSOC;WORD_ADD;
     WORD_RULE `word_add a b:int64 = word_add a c <=> b = c`] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o AP_TERM `val:int64->num`)) THEN
  REWRITE_TAC[GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
  SUBGOAL_THEN `LENGTH (h:term list)+1 < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `1 < 2 EXP 64`;ARITH_RULE `n+1 = 1 <=> n = 0`;LENGTH_EQ_NIL]);;

let HT_WITNESS_HEAD = prove
 (`!nb tb mb names types nodes s packed pred key q p.
    ht_goal_graph nb tb mb names types nodes s /\
    ht_reference types nodes q packed /\ ht_reference types nodes p pred /\
    read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = key /\
    word_ushr key 62 = word 2 /\ ht_hi31 key = word_ushr pred 32 ==>
    ?w. q = Comb p w`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let [g;a;b;k;tag;eq] = CONJUNCTS th in
    let root r = MATCH_MP HT_GOAL_ROOT (CONJ g r) in
    let view = MATCH_MP HT_VIEW_KEY (CONJ g (CONJ (root a) k)) in
    STRIP_ASSUME_TAC(REWRITE_RULE[eq] (MATCH_MP HT_KEY_APP (CONJ view tag))) THEN
    ASSUME_TAC(root b) THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_codes] (MATCH_MP HT_VIEW_CODES g)))) THEN
  ASM_MESON_TAC[]);;

let ht_witness_spec =
 `!pc stack ra ctx i j cells ends room limit tms db h q p.
    ht_slot db i (h,q) /\ ht_slot tms j p ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_witness_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RSI s = word i /\ read RDX s = word j /\
          ht_goal_view ctx tms s /\ ht_proof_store ctx cells ends room limit tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ (h:term list) = [] /\ (?w. q = Comb p w)))
     ht_witness_frame`;;

let HT_WITNESS = prove
 (ht_witness_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_proof_store;ht_goal_view] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `used < 2 EXP 64 /\ i < 2 EXP 64 /\ j < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
    `db:(term list#term)list`;`s:x86state`;`slots:int64`;
    `types:num->type->bool`;`nodes:num->term->bool`;`ws:int64 list`;`i:num`;
    `h:term list`;`q:term`] HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `start:num` STRIP_ASSUME_TAC)] THEN
  let pos = `read (memory :> bytes64 (word_add cells (word(8*start)))) s` in
  let packed = `ht_claim_word cells slots start s` in
  let key = `read (memory :> bytes64 (ht_key_addr mb
             (word_ushr (ht_claim_word cells slots start s) 32))) s` in
  let pred = `read (memory :> bytes64 (word_add slots (word(8*j)))) s` in
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`i:num`;`j:num`;
    `ends:int64`;`cells:int64`;`slots:int64`;`mb:int64`;`start:num`;
    `word(start + LENGTH(h:term list) + 1):int64`;pos;packed;key;pred] HT_WITNESS_CODE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_claim_word];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_witness_test]) THEN
  SUBGOAL_THEN `h:term list = []` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_WITNESS_CLOSED THEN EXISTS_TAC `start:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`;packed;pred;key;
      `q:term`;`p:term`] HT_WITNESS_HEAD) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `h:term list = []`;LENGTH;ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SLOT_READ THEN
  MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN ASM_REWRITE_TAC[]);;

needs "../../proof/full_claim.ml";;

let HT_WITNESS_SUBSET = prove
 (`!policy ds db i p w name k a r vs.
    ht_full_db policy ds db /\ ht_slot db i ([],Comb p w) ==>
    ht_subset_test ds db (LENGTH db - 1 - i) (HSubset name k a r vs p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_slot] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_get db (LENGTH db - 1 - i) [] (Comb p w)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_get] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_lookup db (LENGTH db - 1 - i) = SOME([],Comb p w)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL [`policy:term->bool`;`ds:ht_entry list`;`db:(term list#term)list`;
               `LENGTH(db:(term list#term)list) - 1 - i`;`[]:term list`;`Comb p w`] HT_FULL_GET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o MATCH_MP HT_XPROOF_FORMED)] THEN
  ASM_REWRITE_TAC[ht_subset_test;ht_bind;ht_app;option_INJ;ALL;ht_in_language;
                  GSYM HT_HAS_TYPE;ht_wt] THEN
  MESON_TAC[domain]);;

let HT_WITNESS_MACHINE = prove
 (`!pc stack ra ctx i j cells ends room limit tms db h q p policy ds name k a r vs.
    ht_full_db policy ds db /\ ht_slot db i (h,q) /\ ht_slot tms j p ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_witness_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RSI s = word i /\ read RDX s = word j /\
          ht_goal_view ctx tms s /\ ht_proof_store ctx cells ends room limit tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
           ht_subset_test ds db (LENGTH db - 1 - i) (HSubset name k a r vs p) /\
           ht_inhabited policy ds (HSubset name k a r vs p)))
     ht_witness_frame`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ (h:term list) = [] /\ (?w. q = Comb p w))` THEN
  CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `ht_subset_test ds db (LENGTH db - 1 - i) (HSubset name k a r vs p)` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_WITNESS_SUBSET THEN MAP_EVERY EXISTS_TAC [`policy:term->bool`;`w:term`] THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SUBSET_TEST THEN
      MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`LENGTH(db:(term list#term)list) - 1 - i`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HT_WITNESS THEN ASM_REWRITE_TAC[]]);;
