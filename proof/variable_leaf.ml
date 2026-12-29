(* The experimental variable-only filter at the projection leaf.
   The caller has visited a tag-zero node. First verify the code without
   assuming that the two records describe a well-formed term or name. *)
needs "../../proof/variable_mask.ml";;
needs "../../proof/names.ml";;
needs "../../proof/goal_terms.ml";;

let ht_variable_leaf_mc = define_assert_from_elf "ht_variable_leaf_mc" "../variable_leaf.o"
 [0x48;0x89;0xd8;0x48;0xc1;0xe0;0x04;0x49;0x8b;0x04;0x01;
  0x48;0xc1;0xe8;0x1f;0x48;0xc1;0xe0;0x04;0x4c;0x8b;0x97;
  0x28;0xff;0xff;0xff;0x31;0xd2;0x41;0x80;0x7c;0x02;0xf0;
  0x63;0x74;0x03;0x0f;0xab;0xca;0xc3];;

let HT_VARIABLE_LEAF_EXEC = X86_MK_EXEC_RULE ht_variable_leaf_mc;;

let HT_LEAF_BYTE = prove
 (`!s p. read (memory :> bytes8 p) s = word_zx (read (memory :> bytes64 p) s)`,
  REWRITE_TAC[GSYM VAL_EQ;READ_COMPONENT_COMPOSE;GSYM READ_BYTES_BYTES8;
    bytes64;asword;through;read;VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM (ARITH_RULE `8*8 = 64`)] THEN
  REWRITE_TAC[READ_BYTES_MOD_LEN;REWRITE_RULE[MULT_CLAUSES] (ISPECL [`p:int64`;`8`;`1`] READ_BYTES_MOD)] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_leaf_frame = new_definition
 `ht_leaf_frame = MAYCHANGE [RIP;RSP;RAX;RDX;R10] ,,
                  MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_leaf_value = new_definition
 `ht_leaf_value i w:int32 =
    if (word_zx (w:int64):byte) = word 99 then word 0
    else word_shl (word 1) (val (i:int64) MOD 32)`;;

let ht_variable_leaf_spec =
 `!pc stack ra ctx mb nb i k w.
   ensures x86
     (\s. bytes_loaded s (word pc) ht_variable_leaf_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read RDI s = word_add ctx (word 216) /\ read R9 s = mb /\
          read RCX s = i /\ read RBX s = word_sub i (word 1) /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (ht_key_addr mb i)) s = k /\
          read (memory :> bytes64 (ht_key_addr nb (word_ushr k 31))) s = w)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RDX s = word_zx (ht_leaf_value i w))
     ht_leaf_frame`;;

let HT_VARIABLE_LEAF_RAW = prove
 (ht_variable_leaf_spec,
  REWRITE_TAC[ht_leaf_frame;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_VARIABLE_LEAF_EXEC (1--7) THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add nb
     (word (1 * val (word_shl (word_ushr (k:int64) 31) 4) + 18446744073709551600)))) s7 =
     word_zx (w:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[HT_LEAF_BYTE;prove
     (`word_add nb (word(1 * val(word_shl (i:int64) 4) + 18446744073709551600)):int64 =
      word_add nb (word(1 * val(word_shl (word_sub i (word 1)) 4)))`,
      REWRITE_TAC[MULT_CLAUSES;WORD_ADD;WORD_VAL] THEN
      CONV_TAC WORD_BLAST)] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_VARIABLE_LEAF_EXEC [8] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `(word_zx (w:int64):byte) = word 99` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_VARIABLE_LEAF_EXEC [9;10];
    X86_STEPS_TAC HT_VARIABLE_LEAF_EXEC [9;10;11]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_leaf_value;DIMINDEX_32;WORD_ZX_0] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_32;ARITH_RULE `32 = 2 EXP 5`;
              MOD_MOD_EXP_MIN;ARITH_RULE `MIN (2 EXP 5) 5 = 5`]);;

(* Each suffix record puts its first character in its low byte. Prove
   the two cases for the names accepted by the declaration reader. *)
let HT_LEAF_HEAD = prove
 (`!names w c cs.
     ht_namekey names w (CONS c cs)
     ==> (word_zx w:byte) = word(ht_ascii c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_namekey;CONS_11] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_symbol_key;GSYM VAL_EQ;
    VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN;ARITH_RULE `MIN 64 8 = 8`;ARITH_RULE `2 EXP 8 = 256`] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `256 * i + c = c + 256 * i`] THEN
  REWRITE_TAC[MOD_MULT_ADD]);;

let HT_LEAF_MASK = prove
 (`!names nodes i n x ty w m.
    ht_codes nodes /\ nodes (val i) (Var n ty) /\
    ht_namekey names w n /\ (n = ht_user x \/ n = ht_const x) ==>
    ht_leaf_value i w =
    ht_variable_mask m (ht_named_id nodes) (ht_localize (Var n ty) [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_leaf_value;ht_localize;ht_find_ref;
    ht_variable_mask;ht_variable_ref;ht_ref_mask] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_named_id nodes (Var n ty) = val(i:int64)` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_NAMED_ID THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_user;ht_const]) THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_LEAF_HEAD th]) THEN
  REWRITE_TAC[ht_user_var;ht_var;ht_bind;ht_user;ht_const;NOT_CONS_NIL;
    option_INJ;HD;ht_ascii;VAL_WORD;DIMINDEX_8] THEN
  CONV_TAC (DEPTH_CONV CHAR_EQ_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_REDUCE_CONV `(word 118:byte) = word 99`]);;

(* Instantiate both record reads using the same store relation as the
   goal matcher. No memory writes or stack scratch are needed. *)
let HT_VARIABLE_LEAF = prove
 (`!pc stack ra ctx mb nb tb i names types nodes n x ty m.
    nodes (val i) (Var n ty) /\ (n = ht_user x \/ n = ht_const x) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_variable_leaf_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read RDI s = word_add ctx (word 216) /\ read R9 s = mb /\
          read RCX s = i /\ read RBX s = word_sub i (word 1) /\
          read (memory :> bytes64 ctx) s = nb /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RDX s = word_zx (ht_variable_mask m (ht_named_id nodes)
                                  (ht_localize (Var n ty) [])))
     ht_leaf_frame`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ensures;ht_goal_graph;HT_DAG_GRAPH] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ABBREV_TAC `k = read (memory :> bytes64 (ht_key_addr mb i)) s` THEN
  ABBREV_TAC `w = read (memory :> bytes64
                  (ht_key_addr nb (word_ushr (k:int64) 31))) s` THEN
  SUBGOAL_THEN `ht_key names types nodes k (Var n ty)` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPEC `ht_key names types` HT_GRAPH_FETCH) THEN
    MAP_EVERY EXISTS_TAC [`ts:int64 list`;`i:int64`;`mb:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(names:num->string->bool) (val (word_ushr (k:int64) 31)) (n:string)` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP HT_KEY_FIELDS) THEN
    REWRITE_TAC[ht_shape] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_namekey names w n` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPEC `ht_namekey` HT_GRAPH_FETCH) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`word_ushr (k:int64) 31`;`nb:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_leaf_value i w = ht_variable_mask m (ht_named_id nodes)
                                      (ht_localize (Var n ty) [])`
    (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC HT_LEAF_MASK THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`x:string`] THEN
    ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`mb:int64`;
                `nb:int64`;`i:int64`;`k:int64`;`w:int64`;`s:x86state`]
    (REWRITE_RULE[ensures] HT_VARIABLE_LEAF_RAW)) THEN ASM_REWRITE_TAC[]);;
