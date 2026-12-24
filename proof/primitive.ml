(* Both pure constants use the same predicate-type test in opposite directions. *)
needs "../../proof/predicate.ml";;

let ht_primitive_mc = define_assert_from_elf "ht_primitive_mc" "../primitive.o"
 ([0xe8;0x5a;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x33;0x49;0x89;
   0xd0;0x48;0x85;0xd2;0x48;0x89;0xce;0x48;0x0f;0x45;0xf0;0x48;
   0x89;0xc2;0x48;0x0f;0x45;0xd1;0xe8;0x1d;0x00;0x00;0x00;0x48;
   0x85;0xc0;0x74;0x15;0x49;0xc1;0xe0;0x1f;0x48;0xb8;0x00;0x00;
   0x00;0x00;0x00;0x00;0x00;0x40;0x4c;0x01;0xc0;0x48;0x01;0xd0;
   0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_predicate_mc))));;

let HT_PRIMITIVE_EXEC = X86_MK_EXEC_RULE ht_primitive_mc;;

let ht_primitive_result = new_definition
 `ht_primitive_result names types nodes vs ft sel s <=>
    (read RAX s = word 0 /\ ht_typed_node vs 99 ft [if sel then 64 else 61] = NONE) \/
    (?tm. ~(read RAX s = word 0) /\
          ht_typed_node vs 99 ft [if sel then 64 else 61] = SOME tm /\
          ht_key names types nodes (read RAX s) tm /\ typeof tm = ft /\ val(read RAX s) < 2 EXP 63)`;;

let HT_PRIMITIVE_BAD = prove
 (`!vs ft sel.
    ~(?x. ft = (if sel then Fun (Fun x Bool) x else Fun x (Fun x Bool)))
    ==> ht_typed_node vs 99 ft [if sel then 64 else 61] = NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (MESON[cases "option"] `(!tm:term. ~(w = SOME tm)) ==> w = NONE`) THEN
  REWRITE_TAC[HT_TYPED_NODE;ARITH_EQ;CONS_11;GSYM HT_HAS_TYPE] THEN
  FIRST_X_ASSUM MP_TAC THEN BOOL_CASES_TAC `sel:bool` THEN
  REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[typeof]);;

let HT_PRIMITIVE_GOOD = prove
 (`!names types nodes vs ft sel i x s.
    types i x /\ i < 2 EXP 31 /\
    ft = (if sel then Fun (Fun x Bool) x else Fun x (Fun x Bool)) /\
    read RAX s = ht_pack 1 (if sel then 1 else 0) i
    ==> ht_primitive_result names types nodes vs ft sel s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_primitive_result] THEN
  DISJ2_TAC THEN EXISTS_TAC `if sel then Select x else Equal x` THEN
  SUBGOAL_THEN `(if sel then 1 else 0) < 2 EXP 31` ASSUME_TAC THENL
   [COND_CASES_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;HT_PACK_VAL;ARITH_RULE `1 < 4`;VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BOOL_CASES_TAC `sel:bool` THEN
    REWRITE_TAC[HT_TYPED_NODE;ARITH_EQ;CONS_11;GSYM HT_HAS_TYPE;typeof;ht_wt] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_key] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[ht_wt];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`1`;`if sel then 1 else 0`;`i:num`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 < 4`] THEN
    BOOL_CASES_TAC `sel:bool` THEN ASM_REWRITE_TAC[ht_shape];
    CONJ_TAC THENL [BOOL_CASES_TAC `sel:bool` THEN REWRITE_TAC[typeof];
      MATCH_MP_TAC HT_LOWER_PACK THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

let ht_primitive_spec =
 `!names types nodes ks vs f ft sel base pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    types f ft /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
      [(word pc,LENGTH ht_primitive_mc);(base,16*LENGTH ks)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_primitive_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word f;word(if sel then 1 else 0)] s /\
           ht_key_reads ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_primitive_result names types nodes vs ft sel s)
      (MAYCHANGE [RIP;RSP;RAX;RCX;RDX;RSI;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16))])`;;

let HT_PRIMITIVE = prove
 (ht_primitive_spec,
  REWRITE_TAC[ALL;fst HT_PRIMITIVE_EXEC;C_ARGUMENTS;SOME_FLAGS;HT_STORAGE;ht_key_reads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_PRIMITIVE_EXEC [1] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_primitive_mc,HT_PRIMITIVE_EXEC,95,ht_unfun_mc,REWRITE_RULE[HT_STORAGE;ht_key_reads] HT_UNFUN)
   [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;`f:num`;
    `ft:type`;`base:int64`;`pc + 95`;`word_sub stack (word 8):int64`;`word(pc+5):int64`] 2 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_unfun_result types ft s2` THEN REWRITE_TAC[ht_unfun_result] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:type`
     (X_CHOOSE_THEN `v:type` STRIP_ASSUME_TAC))))) THENL
   [X86_STEPS_TAC HT_PRIMITIVE_EXEC (3--6) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_primitive_result] THEN
    MATCH_MP_TAC HT_PRIMITIVE_BAD THEN BOOL_CASES_TAC `sel:bool` THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_PRIMITIVE_EXEC [3] THEN
  SUBGOAL_THEN `~(val(word i:int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_EQ_0] THEN ASM_MESON_TAC[HT_ID_WORD];ALL_TAC] THEN
  X86_STEPS_TAC HT_PRIMITIVE_EXEC (4--11) THEN
  SUBGOAL_THEN
   `!a b. (if ~(val(word(if sel then 1 else 0):int64) = 0) then word a else word b):int64 =
          word(if sel then a else b)`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [BOOL_CASES_TAC `sel:bool` THEN REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH_EQ];ALL_TAC] THEN
  SUBGOAL_THEN
   `(types:num->type->bool) (if sel then i else j) (if sel then u else v) /\
    types (if sel then j else i) (if sel then v else u)` STRIP_ASSUME_TAC THENL
   [BOOL_CASES_TAC `sel:bool` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_primitive_mc,HT_PRIMITIVE_EXEC,64,ht_predicate_mc,REWRITE_RULE[HT_STORAGE;ht_key_reads] HT_PREDICATE)
   [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
    `if sel then i:num else j`;`if sel then u:type else v`;
    `if sel then j:num else i`;`if sel then v:type else u`;
    `base:int64`;`pc + 64`;`word_sub stack (word 8):int64`;`word(pc+35):int64`] 12 THEN
  HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `(if sel then u else v) = Fun (if sel then v else u) Bool` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_PRIMITIVE_EXEC (13--16) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_primitive_result] THEN MATCH_MP_TAC HT_PRIMITIVE_BAD THEN
    UNDISCH_TAC `~((if sel then u else v) = Fun (if sel then v else u) Bool)` THEN
    BOOL_CASES_TAC `sel:bool` THEN REWRITE_TAC[type_INJ] THEN MESON_TAC[]] THEN
  X86_STEPS_TAC HT_PRIMITIVE_EXEC (13--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_PRIMITIVE_GOOD THEN
  MAP_EVERY EXISTS_TAC [`if sel then j:num else i`;`if sel then v:type else u`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(if sel then u else v) = Fun (if sel then v else u) Bool` THEN
  BOOL_CASES_TAC `sel:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE);;
