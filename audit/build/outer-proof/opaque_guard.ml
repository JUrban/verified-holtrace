(* The tag check inspects the full word before reading a name. The
   only byte comparison then examines the first character of that name. *)
needs "../outer-proof/opaque_gate.ml";;
needs "../outer-proof/soperand.ml";;

let HT_OG_BYTE = prove
 (`!s p. read (memory :> bytes8 p) s = word_zx (read (memory :> bytes64 p) s)`,
  REWRITE_TAC[GSYM VAL_EQ;READ_COMPONENT_COMPOSE;GSYM READ_BYTES_BYTES8;
    bytes64;asword;through;read;VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_8] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM (ARITH_RULE `8*8 = 64`)] THEN
  REWRITE_TAC[READ_BYTES_MOD_LEN;REWRITE_RULE[MULT_CLAUSES] (ISPECL [`p:int64`;`8`;`1`] READ_BYTES_MOD)] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_OG_USER = prove
 (`!names types nodes k tm w.
    ht_key names types nodes k tm /\ word_ushr k 62 = word 0 /\
    (!x. names (val(word_ushr k 31)) x ==> ht_namekey names w x) /\
    word_zx w:byte = word 118 ==> ht_user_var tm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x ty. tm = Var x ty /\ names (val(word_ushr k 31)) x /\
    types (val(ht_lo31 k)) ty` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_KEY_VAR THEN EXISTS_TAC `nodes:num->term->bool` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(REWRITE_RULE[ht_namekey] (MP (SPEC `x:string` th) h)))) THEN
  MP_TAC(SPECL [`i:num`;`c:char`] HT_EX_CHAR) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `w = ht_symbol_key i (ht_ascii c)`]) THEN
  ASM_REWRITE_TAC[HT_USER_VAR;ht_user;CONS_11] THEN DISCH_TAC THEN
  EXISTS_TAC `cs:string` THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC `c:char` HT_ASCII_BOUND) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ht_ascii c = 118` ASSUME_TAC THENL
   [SUBGOAL_THEN `word(ht_ascii c):byte = word 118` MP_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_8] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `2 EXP 8 = 256`] THEN CONV_TAC NUM_REDUCE_CONV];
    MP_TAC(SPEC `c:char` HT_CHAR) THEN ASM_REWRITE_TAC[ht_char;HD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MESON_TAC[]]);;

let ht_og_slot = new_definition
 `ht_og_slot ctx i s = read (memory :> bytes64
     (ht_cell (read (memory :> bytes64 (word_add ctx (word 120))) s) i)) s`;;

let ht_og_is_user = new_definition
 `ht_og_is_user ctx i s <=>
    word_ushr (ht_ex_read ctx 64 i s) 62 = word 0 /\
    (word_zx (ht_ex_read ctx 0 (word_ushr (ht_ex_read ctx 64 i s) 31) s):byte) = word 118`;;

let ht_og_ready = new_definition
 `ht_og_ready ctx tms s <=>
    LENGTH tms < 2 EXP 64 /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
    !i t. ht_slot tms i t ==>
       (ht_og_is_user ctx (word_ushr (ht_og_slot ctx i s) 32) s ==> ht_user_var t) /\
       (!x ty b. t = Abs x ty b /\
          ht_og_is_user ctx (ht_hi31 (ht_ex_read ctx 64 (word_ushr (ht_og_slot ctx i s) 32) s)) s
          ==> ht_user_var (Var x ty))`;;

let HT_OG_VALID = prove
 (`!nb tb mb names types nodes ctx s i t.
    ht_goal_graph nb tb mb names types nodes s /\
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    nodes (val i) t ==>
    (ht_og_is_user ctx i s ==> ht_user_var t) /\
    ht_key names types nodes (ht_ex_read ctx 64 i s) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH;ht_og_is_user;ht_ex_read;WORD_ADD_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ht_key names types nodes (read (memory :> bytes64 (ht_key_addr mb i)) s) t` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPEC `ht_key names types` HT_GRAPH_FETCH) THEN
     MAP_EVERY EXISTS_TAC [`ts:int64 list`;`i:int64`;`mb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_OG_USER THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `read (memory :> bytes64 (ht_key_addr mb i)) s`;
      `read (memory :> bytes64 (ht_key_addr nb (word_ushr
           (read (memory :> bytes64 (ht_key_addr mb i)) s) 31))) s`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ISPEC `ht_namekey` HT_GRAPH_FETCH) THEN MAP_EVERY EXISTS_TAC [`ns:int64 list`;
    `word_ushr (read (memory :> bytes64 (ht_key_addr mb i)) s) 31`;`nb:int64`;`s:x86state`] THEN
  ASM_REWRITE_TAC[]);;

let HT_OG_READY = prove
 (`!ctx nb tb mb names types nodes tms slots ws s.
    ht_goal_graph nb tb mb names types nodes s /\
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
    ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s /\ LENGTH tms < 2 EXP 64
    ==> ht_og_ready ctx tms s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let graph = CONJUNCT1 h in
    let valid = SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`ctx:int64`;`s:x86state`] HT_OG_VALID in
    STRIP_ASSUME_TAC h THEN ASM_REWRITE_TAC[ht_og_ready] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ht_reference types nodes t (ht_og_slot ctx i s)`
      (fun r -> ASSUME_TAC(MATCH_MP HT_GOAL_ROOT (CONJ graph r))) THENL
     [ASM_REWRITE_TAC[ht_og_slot;ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
      MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL [`word_ushr (ht_og_slot ctx i s) 32`;`t:term`] valid) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_KEY_FIELDS) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ht_hi31 (ht_ex_read ctx 64 (word_ushr (ht_og_slot ctx i s) 32) s)`;
      `Var x ty`] valid) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(fun th ->
       if fst(strip_comb(concl th)) = `ht_shape` then MP_TAC th else failwith "shape") THEN
      ASM_REWRITE_TAC[ht_shape] THEN MESON_TAC[];ASM_MESON_TAC[]]));;
