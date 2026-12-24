(* The caller holds its two resolved references and declared type ID.
   The assembly calls the verified type test, then rejects or interns. *)
needs "../../proof/app.ml";;
needs "../../proof/term_hash.ml";;

let ht_apply_mc = define_assert_from_elf "ht_apply_mc" "../apply.o"
 ([0x4d;0x89;0xc2;0x4d;0x89;0xcb;0xe8;0x8c;0x00;0x00;0x00;0x48;
   0x85;0xc0;0x75;0x01;0xc3;0x48;0x89;0xc1;0x4c;0x89;0xd7;0x4c;0x89;
   0xde;0x48;0x8b;0x54;0x24;0x08;0x4c;0x8b;0x44;0x24;0x10]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_near_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_app_mc))));;

let HT_APPLY_EXEC = X86_MK_EXEC_RULE ht_apply_mc;;

let HT_COMB_NONZERO = prove
 (`!i j. i < 2 EXP 31 /\ j < 2 EXP 31 ==> ~(val(ht_pack 2 i j) = 0)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`2`;`i:num`;`j:num`] HT_PACK_VAL) THEN
  ASM_ARITH_TAC);;

let HT_APPLY_SUBROUTINE = prove
 (`!tybase i j f x y k base ts cap tbl pc stack ra.
    i < 2 EXP 31 /\ j < 2 EXP 31 /\
    SUC f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (word pc,LENGTH ht_apply_mc) (word_sub stack (word 8),8) /\
    nonoverlapping (word_add tybase (word(16*f)),8) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_apply_mc);(word_sub stack (word 8),32)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_apply_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tbl /\
           C_ARGUMENTS [tybase;ht_ref i (SUC f);ht_ref j x;word y;base;word(LENGTH ts)] s /\
           read (memory :> bytes64 (word_add tybase (word(16*f)))) s = k /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result (ht_term_hash cap) ts base tbl (2 EXP 28)
            (if k = ht_pack 2 x y then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_add tbl (word(8*ht_term_hash cap (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_APPLY_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[HT_STORAGE;ht_heads] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_APPLY_EXEC [1;2;3] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_apply_mc,HT_APPLY_EXEC,151,ht_app_mc,HT_APP_SUBROUTINE)
   [`tybase:int64`;`i:num`;`j:num`;`f:num`;`x:num`;`y:num`;`k:int64`;
    `pc + 151`;`word_sub stack (word 8):int64`;`word(pc+11):int64`] 4 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
  ASM_CASES_TAC `k = ht_pack 2 x y` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads] THENL
   [ALL_TAC;
    X86_STEPS_TAC HT_APPLY_EXEC [5;6;7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_APPLY_EXEC [5;6] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_COMB_NONZERO
    (CONJ (ASSUME `i < 2 EXP 31`) (ASSUME `j < 2 EXP 31`))]) THEN
  SUBGOAL_THEN `~(val(ht_pack 2 i j) < 2 EXP 63)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_UPPER_PACK THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_APPLY_EXEC [7;8;9;10;11] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 2 i j`] HT_TERM_HASH_BOUND) THEN
  SUBGOAL_THEN `cap <= 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_apply_mc,HT_APPLY_EXEC,36,ht_near_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_TERM_PAIR)
   [`ts:int64 list`;`ht_pack 2 i j`;`base:int64`;`cap:num`;`tbl:int64`;
    `pc + 36`;`stack:int64`;`ra:int64`] 12 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_APPLY_TYPED = prove
 (`!names types nodes ks ts i j f x y fn arg ty tybase base cap tbl pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    types f (typeof fn) /\ types x (typeof arg) /\ types y ty /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (word pc,LENGTH ht_apply_mc) (word_sub stack (word 8),8) /\
    nonoverlapping (word_add tybase (word(16*(f-1))),8) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_apply_mc);(word_sub stack (word 8),32)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_apply_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tbl /\
           C_ARGUMENTS [tybase;ht_ref i f;ht_ref j x;word y;base;word(LENGTH ts)] s /\
           ht_key_reads ks tybase s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts tbl (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result (ht_term_hash cap) ts base tbl (2 EXP 28)
            (if Comb fn arg has_type ty then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_add tbl (word(8*ht_term_hash cap (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[HT_DAG_GRAPH] th)) THEN
  SUBGOAL_THEN `welltyped fn /\ welltyped arg` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_DAG_WT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (ts:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `0 < f /\ i < 2 EXP 31 /\ j < 2 EXP 31 /\
                  f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  MP_TAC(SPEC `f:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1]) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add tybase (word(16*l)))) s =
       ht_pack 2 x y <=> Comb fn arg has_type ty` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_COMB_TYPE] THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
         `SUC l`;`x:num`;`y:num`;`typeof fn`;`typeof arg`;`ty:type`;
         `tybase:int64`;`s:x86state`] HT_FUN_READ) THEN
    ASM_REWRITE_TAC[SUC_SUB1];ALL_TAC] THEN
  MP_TAC(SPECL [`tybase:int64`;`i:num`;`j:num`;`l:num`;`x:num`;`y:num`;
      `read (memory :> bytes64 (word_add tybase (word(16*l)))) s`;
      `base:int64`;`ts:int64 list`;`cap:num`;`tbl:int64`;
      `pc:num`;`stack:int64`;`ra:int64`] HT_APPLY_SUBROUTINE) THEN
  ASM_REWRITE_TAC[ensures;SUC_SUB1] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let ht_apply_post = new_definition
 `ht_apply_post names types nodes ts t ty key cap base tbl s <=>
   (if val(read RAX s) = 0 then
      (~(t has_type ty) \/ (~MEM key ts /\ LENGTH ts = cap)) /\
      ht_dictionary (ht_term_hash cap) cap base tbl (2 EXP 28) ts s
    else
      t has_type ty /\
      ?ts' nodes'. ht_dictionary (ht_term_hash cap) cap base tbl (2 EXP 28) ts' s /\
            ht_dag names types nodes' ts' /\ nodes' (val(read RAX s)) t /\
            LENGTH ts' = (if MEM key ts then LENGTH ts else SUC(LENGTH ts)) /\
            (!i x. nodes i x ==> nodes' i x))`;;

let HT_APPLY_POST = prove
 (`!names types nodes ts i j fn arg ty cap base tbl s.
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ht_intern_result (ht_term_hash cap) ts base tbl (2 EXP 28)
       (if Comb fn arg has_type ty then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s
    ==> ht_apply_post names types nodes ts (Comb fn arg) ty (ht_pack 2 i j) cap base tbl s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_apply_post] THEN
  ASM_CASES_TAC `Comb fn arg has_type ty` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN MATCH_MP_TAC HT_DAG_INTERN_POST THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `LENGTH (ts:int64 list) < 2 EXP 31` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_MESON_TAC[HT_APP_KEY]];
    REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0;ht_dictionary] THEN ASM_MESON_TAC[ht_dag]]);;

let HT_APPLY_CONTRACT = prove
 (`!names types nodes ks ts i j f x y fn arg ty tybase base cap tbl pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    types f (typeof fn) /\ types x (typeof arg) /\ types y ty /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (word pc,LENGTH ht_apply_mc) (word_sub stack (word 8),8) /\
    nonoverlapping (word_add tybase (word(16*(f-1))),8) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_apply_mc);(word_sub stack (word 8),32)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_apply_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tbl /\
           C_ARGUMENTS [tybase;ht_ref i f;ht_ref j x;word y;base;word(LENGTH ts)] s /\
           ht_key_reads ks tybase s /\
           ht_dictionary (ht_term_hash cap) cap base tbl (2 EXP 28) ts s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_apply_post names types nodes ts (Comb fn arg) ty (ht_pack 2 i j) cap base tbl s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_add tbl (word(8*ht_term_hash cap (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_term_hash cap) ts base tbl (2 EXP 28)
           (if Comb fn arg has_type ty then ht_intern (ht_term_hash cap) cap ts (ht_pack 2 i j) else NONE) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_APPLY_POST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`] HT_APPLY_TYPED) THEN ASM_REWRITE_TAC[]]);;
