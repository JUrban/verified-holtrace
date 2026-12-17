(* The two low halves are type IDs. The two high halves are term IDs.
   Function domain and codomain equality require just one record read. *)
needs "../../proof/typegraph.ml";;

let ht_app_mc = define_assert_from_elf "ht_app_mc" "../app.o"
 [0x89;0xf0;0x48;0x8d;0x44;0x00;0xfe;0x41;0x89;0xd0;0x49;0xb9;
  0x00;0x00;0x00;0x00;0x00;0x00;0x00;0x80;0x49;0xc1;0xe0;0x1f;
  0x4c;0x01;0xc9;0x49;0x01;0xc8;0x4c;0x3b;0x04;0xc7;0x75;0x14;
  0x48;0xc1;0xee;0x20;0x48;0xc1;0xea;0x20;0x48;0xc1;0xe6;0x1f;
  0x48;0x8d;0x04;0x16;0x4c;0x01;0xc8;0xc3;0x31;0xc0;0xc3];;

let HT_APP_EXEC = X86_MK_EXEC_RULE ht_app_mc;;

let ht_ref = new_definition
 `ht_ref i f:int64 = word_join (word i:int32) (word f:int32)`;;
let HT_REF_HALVES = prove
 (`!i f. i < 2 EXP 31 /\ f < 2 EXP 31 ==>
    word_zx (word_zx (ht_ref i f):int32):int64 = word f /\
    word_ushr (ht_ref i f) 32 = word i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_ref] THENL
   [TRANS_TAC EQ_TRANS `word_zx (word f:int32):int64`;
    TRANS_TAC EQ_TRANS `word_zx (word i:int32):int64`] THEN
  CONJ_TAC THEN TRY (BITBLAST_TAC THEN NO_TAC) THEN
  REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 31 ==> n < 2 EXP 32`]);;


let HT_APP_SUBROUTINE = prove
 (`!base i j f x y k pc stack ra.
    i < 2 EXP 31 /\ j < 2 EXP 31 /\
    SUC f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_app_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;ht_ref i (SUC f);ht_ref j x;word y] s /\
           read (memory :> bytes64 (word_add base (word(16*f)))) s = k)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = (if k = ht_pack 2 x y then ht_pack 2 i j else word 0))
      (MAYCHANGE [RIP;RSP;RAX;RSI;RDX;RCX;R8;R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_APP_EXEC [1;2;3] THEN
  SUBGOAL_THEN `f < 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP HT_REF_HALVES
    (CONJ (ASSUME `i < 2 EXP 31`) (ASSUME `SUC f < 2 EXP 31`));
    MATCH_MP HT_REF_HALVES (CONJ (ASSUME `j < 2 EXP 31`) (ASSUME `x < 2 EXP 31`));
    MATCH_MP HT_PAIR_OFFSET th])) THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC (MATCH_MP HT_PAIR_OFFSET th)) THEN
  X86_STEPS_TAC HT_APP_EXEC [4;5;6;7;8;9] THEN
  SUBGOAL_THEN
   `(val(word_sub (word_add (word_shl (word x) 31)
                (word_add (word y) (word 9223372036854775808))) k:int64) = 0 <=>
     k = ht_pack 2 x y)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ;WORD_SHL_WORD;GSYM WORD_ADD;ht_pack] THEN
    GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `k = ht_pack 2 x y` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_APP_EXEC [10;11;12;13;14;15] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_REF_HALVES] THEN
    REWRITE_TAC[WORD_SHL_WORD;MULT_CLAUSES;WORD_VAL;GSYM WORD_ADD;ht_pack] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    X86_STEPS_TAC HT_APP_EXEC [10;11] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let HT_COMB_TYPE = prove
 (`!fn arg ty. welltyped fn /\ welltyped arg ==>
    (Comb fn arg has_type ty <=> typeof fn = Fun (typeof arg) ty)`,
  REWRITE_TAC[GSYM HT_HAS_TYPE;ht_wt;typeof;HT_WT] THEN MESON_TAC[codomain]);;

let HT_APP_CORRECT = prove
 (`!names types nodes ks ts i j f x y fn arg ty base pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ LENGTH ts < 2 EXP 31 /\
    nodes i fn /\ nodes j arg /\
    types f (typeof fn) /\ types x (typeof arg) /\ types y ty
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_app_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;ht_ref i f;ht_ref j x;word y] s /\
           ht_storage ht_hash ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = (if Comb fn arg has_type ty then ht_pack 2 i j else word 0))
      (MAYCHANGE [RIP;RSP;RAX;RSI;RDX;RCX;R8;R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[HT_DAG_GRAPH] th)) THEN
  SUBGOAL_THEN `welltyped fn /\ welltyped arg` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_DAG_WT];ALL_TAC] THEN
  SUBGOAL_THEN `0 < f /\ i < 2 EXP 31 /\ j < 2 EXP 31 /\
                  f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  MP_TAC(SPEC `f:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add base (word(16*l)))) s =
       ht_pack 2 x y <=> Comb fn arg has_type ty` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_COMB_TYPE] THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
         `SUC l`;`x:num`;`y:num`;`typeof fn`;`typeof arg`;`ty:type`;
         `ht_hash:int64->num`;`base:int64`;`s:x86state`] HT_FUN_READ) THEN
    ASM_REWRITE_TAC[SUC_SUB1];ALL_TAC] THEN
  MP_TAC(SPECL [`base:int64`;`i:num`;`j:num`;`l:num`;`x:num`;`y:num`;
      `read (memory :> bytes64 (word_add base (word(16*l)))) s`;
      `pc:num`;`stack:int64`;`ra:int64`] HT_APP_SUBROUTINE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let ht_reference = new_definition
 `ht_reference types nodes tm w <=>
    ?i f. nodes i tm /\ types f (typeof tm) /\ w = ht_ref i f`;;

let HT_REFERENCES_EXTEND = prove
 (`!types nodes types' nodes' tms ws.
    ht_entries (ht_reference types nodes) tms ws /\
    (!i x. types i x ==> types' i x) /\ (!i x. nodes i x ==> nodes' i x) ==>
    ht_entries (ht_reference types' nodes') tms ws`,
  REWRITE_TAC[ht_entries;ht_reference] THEN MESON_TAC[]);;

let HT_APP_LINE = prove
 (`!p q tms xs ty. ht_indices (LENGTH tms) [p;q] xs [] ==>
    ht_typed_node tms 101 ty xs =
    (if Comb (EL p tms) (EL q tms) has_type ty
     then SOME(Comb (EL p tms) (EL q tms)) else NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM HT_READ_PAIR] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ht_typed_node;ht_candidate;ht_read_node;ht_bind;ARITH_EQ;
                  HT_HAS_TYPE]);;

let HT_APP_KEY = prove
 (`!names types nodes ts i j fn arg ty.
    ht_dag names types nodes ts /\ LENGTH ts < 2 EXP 31 /\
    nodes i fn /\ nodes j arg /\ Comb fn arg has_type ty ==>
    ~(ht_pack 2 i j = word 0) /\ ht_key names types nodes (ht_pack 2 i j) (Comb fn arg)`,
  REWRITE_TAC[HT_DAG_GRAPH;GSYM HT_HAS_TYPE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 31 /\ j < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN
    ASM_SIMP_TAC[HT_PACK_VAL;ARITH_RULE `2 < 4`] THEN ARITH_TAC;
    ASM_REWRITE_TAC[ht_key] THEN MAP_EVERY EXISTS_TAC [`2`;`i:num`;`j:num`] THEN
    ASM_REWRITE_TAC[ht_shape;ARITH_RULE `2 < 4`]]);;

let HT_APP_DECLARATION = prove
 (`!names types nodes ks ts tms ws p q xs y ty base pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ LENGTH ts < 2 EXP 31 /\
    ht_entries (ht_reference types nodes) tms ws /\
    ht_indices (LENGTH tms) [p;q] xs [] /\ types y ty
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_app_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;EL p ws;EL q ws;word y] s /\
           ht_storage ht_hash ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 <=> ht_typed_node tms 101 ty xs = NONE) /\
           (!tm. ht_typed_node tms 101 ty xs = SOME tm ==>
                 ht_key names types nodes (read RAX s) tm /\ tm has_type ty))
      (MAYCHANGE [RIP;RSP;RAX;RSI;RDX;RCX;R8;R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC (REWRITE_RULE[ALL] (MATCH_MP HT_INDICES th))) THEN
  SUBGOAL_THEN `?i f j x.
     nodes i (EL p (tms:term list)) /\ nodes j (EL q tms) /\
     types f (typeof (EL p tms)) /\ types x (typeof (EL q tms)) /\
     EL p ws = ht_ref i f /\ EL q ws = ht_ref j x`
   (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `ht_entries (ht_reference types nodes) tms ws` THEN
    REWRITE_TAC[ht_entries;ht_reference] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_POSTCONDITION_TAC
   `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
        read RAX s = (if Comb (EL p tms) (EL q tms) has_type ty then ht_pack 2 i j else word 0)` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HT_APP_LINE th]) THEN
    ASM_CASES_TAC `Comb (EL p tms) (EL q tms) has_type ty` THEN
    ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN ASM_MESON_TAC[HT_APP_KEY];
    MATCH_MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ks:int64 list`;`ts:int64 list`] HT_APP_CORRECT) THEN
    ASM_REWRITE_TAC[]]);;
