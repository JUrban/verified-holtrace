(* The exact 204-byte entry point used by the hybrid test harness. *)
needs "../../proof/bin_guard.ml";;

let ht_bin_comb_mc = define_assert_from_elf "ht_bin_comb_mc" "../bin_comb.o"
 (map (dest_small_numeral o rand)
   (dest_list(rhs(concl ht_bin_guard_mc)) @ dest_list(rhs(concl ht_bin_apply_mc))));;

let HT_BIN_COMB_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_comb_mc <=>
    bytes_loaded s (word pc) ht_bin_guard_mc /\
    bytes_loaded s (word(pc+115)) ht_bin_apply_mc`,
  REWRITE_TAC[prove(`ht_bin_comb_mc = APPEND ht_bin_guard_mc ht_bin_apply_mc`,
    REWRITE_TAC[ht_bin_comb_mc;ht_bin_guard_mc;ht_bin_apply_mc;APPEND]);
    bytes_loaded_append;GSYM WORD_ADD;fst HT_BIN_GUARD_EXEC]);;

let ht_bin_types = new_definition
 `ht_bin_types types table limit (s:x86state) <=>
    !tx:int32. val tx < limit ==>
      ?op a b. read (memory :> bytes32 (ht_bin_slot types tx 0)) s = op /\
               read (memory :> bytes32 (ht_bin_slot types tx 8)) s = a /\
               read (memory :> bytes32 (ht_bin_slot types tx 12)) s = b /\
               ht_bin_type_row table tx op a b /\
               (op = word 4 ==> val b < limit)`;;

let ht_bin_comb_space = new_definition
 `ht_bin_comb_space pc stack nodes nt <=>
    ht_bin_tables nodes nt /\
    ALLPAIRS nonoverlapping [(word pc:int64,204);(stack:int64,8)]
      [(nodes,2147483648);(nt,536870912)]`;;

let HT_BIN_COMB_SPACE = prove
 (`!pc stack nodes nt z.
    ht_bin_comb_space pc stack nodes nt /\ val(z:int32) < 134217728 ==>
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word (pc+115),LENGTH ht_bin_apply_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]`,
  REWRITE_TAC[ht_bin_comb_space;ht_bin_tables;ht_bin_slot;ht_bin_index;ADD_CLAUSES;
              fst HT_BIN_APPLY_EXEC;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

(* Use the two exact frames in sequence. On a bad index the machine
   returns from the prefix itself and changes no memory. *)
let ht_bin_comb_frame = new_definition
 `ht_bin_comb_frame nodes nt n p x w =
    let prefix = MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,,
                 MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] in
    let z = ht_bin_dest n p w in
    if ht_bin_allowed n p x w then
      prefix ,,
      (MAYCHANGE [RIP;RSP;RAX;RCX;RDX;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
       MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)])
    else prefix`;;

let HT_BIN_CHAIN = prove
 (`!pre post frame. ensures x86 pre post frame ==>
    !goal s. pre s /\ (!t. post t /\ frame s t ==> eventually x86 goal t)
             ==> eventually x86 goal s`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM (BETA_RULE (ISPECL [`x86`;`\t:x86state. (post t /\ frame (s:x86state) t)`;
                              `goal:x86state->bool`] EVENTUALLY_IMP_EVENTUALLY))] THEN
  ASM_MESON_TAC[]);;

let HT_BIN_CHAIN_TAC th =
  MATCH_MP_TAC(BETA_RULE(MATCH_MP HT_BIN_CHAIN th)) THEN CONJ_TAC;;

let ht_bin_comb_spec =
 `!pc stack ra nodes nt types (x:int32) (w:int32) (n:int32) (p:int32)
    es bits table limit leaf g.
    ht_bin_comb_space pc stack nodes nt ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_comb_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx w;word_join p n] s /\
          ht_bin_types types table limit s /\
          ht_bin_graph es bits table limit leaf (val n) (val p) g (ht_bin_rows nodes nt s))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/
           read RAX s = word 1 /\ ht_bin_allowed n p x w /\
           ht_bin_graph es bits table limit leaf (ht_bin_next_n n w) (ht_bin_next_p p w)
             (ht_bin_add g (ht_bin_dest n p w) (HAppM (g x) (g (ht_bin_arg w))))
             (ht_bin_rows nodes nt s)))
     (ht_bin_comb_frame nodes nt n p x w)`;;

let HT_BIN_COMB = prove
 (ht_bin_comb_spec,
  REWRITE_TAC[ensures;HT_BIN_COMB_BYTES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC (SPEC_ALL HT_BIN_GUARD_RAW) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `ht_bin_allowed n p x w` THEN
  ASM_REWRITE_TAC[ht_bin_comb_frame;LET_DEF;LET_END_DEF] THENL
   [ALL_TAC; STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC th THEN ASSUME_TAC (MATCH_MP HT_BIN_GUARD_READ th))) THEN
  FIRST_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "entry") o
     REWRITE_RULE[ht_bin_graph] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_bin_graph`)) THEN
  MP_TAC (SPECL [`n:int32`;`p:int32`;`x:int32`;`w:int32`;`g:int32->ht_plain_tm`]
    HT_BIN_ALLOWED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN
  SUBGOAL_THEN `val(ht_bin_dest n p w) < 134217728` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BIN_LIVE];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_comb_space] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_bin_comb_space`)) THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;
    `ht_bin_dest n p w`] HT_BIN_COMB_SPACE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  let fields i names =
    USE_THEN "entry" (MP_TAC o SPEC i) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ht_bin_child];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (el 0 names) (X_CHOOSE_THEN (el 1 names)
      (X_CHOOSE_THEN (el 2 names) (X_CHOOSE_THEN (el 3 names) STRIP_ASSUME_TAC)))) in
  fields `x:int32` [`ux:int32`;`vx:int32`;`tx:int32`;`fx:int64`] THEN
  fields `ht_bin_arg w` [`uy:int32`;`vy:int32`;`ty:int32`;`fy:int64`] THEN
  FIRST_ASSUM (MP_TAC o SPEC `tx:int32` o REWRITE_RULE[ht_bin_types] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_bin_types`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc+115`;`stack:int64`;`ra:int64`;`nodes:int64`;`nt:int64`;`types:int64`;
    `x:int32`;`ht_bin_arg w`;`ht_bin_dest n p w`;`tx:int32`;`ty:int32`;`op:int32`;
    `a:int32`;`b:int32`;`fx:int64`;`fy:int64`;`es:ht_plain_entry list`;
    `bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;`limit:num`;
    `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`val(n:int32)`;`val(p:int32)`;
    `g:int32->ht_plain_tm`;`ht_bin_next_n n w`;`ht_bin_next_p p w`]
    HT_BIN_INSERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_bin_rows nodes nt u = ht_bin_rows nodes nt s` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;ht_bin_rows;ht_bin_node;READ_COMPONENT_COMPOSE] THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_rows;ht_bin_node;READ_COMPONENT_COMPOSE;bytes_loaded]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;ht_bin_dest];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[seq] THEN
  REWRITE_TAC[] THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
