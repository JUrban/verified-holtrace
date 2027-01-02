(* The untrusted arrow index can be out of range. In that case the
   machine returns before its load, and we need no property of the row. *)
needs "../../proof/bin_abs_insert.ml";;

let HT_BIN_TYPES_ANY = prove
 (`!types table limit s. ht_bin_types types table limit s ==>
    !i. ?op a b.
      read (memory :> bytes32 (ht_bin_slot types i 0)) s = op /\
      read (memory :> bytes32 (ht_bin_slot types i 8)) s = a /\
      read (memory :> bytes32 (ht_bin_slot types i 12)) s = b /\
      (val i < limit ==> ht_bin_type_row table i op a b)`,
  REWRITE_TAC[ht_bin_types] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `val(i:int32) < limit` THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let ht_abs_result = new_definition
 `ht_abs_result es bits table limit leaf n' p' g nodes nt x y z s <=>
   ?name a. g x = HVarM (ht_user name) a /\
     ht_bin_graph es bits table limit leaf n' p'
       (ht_bin_add g z (HAbsM (ht_user name) a (g y))) (ht_bin_rows nodes nt s)`;;

let ht_bin_fields i names =
  USE_THEN "entry" (MP_TAC o SPEC i) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_bin_child];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN (el 0 names) (X_CHOOSE_THEN (el 1 names)
    (X_CHOOSE_THEN (el 2 names) (X_CHOOSE_THEN (el 3 names) STRIP_ASSUME_TAC))));;

let HT_BIN_UNCHANGED_TAC =
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_rows;ht_bin_node;READ_COMPONENT_COMPOSE;bytes_loaded]) THEN
  ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];;

let HT_BIN_ROWS_EQUAL = prove
 (`!nodes nt s t. read memory t = read memory s ==> ht_bin_rows nodes nt t = ht_bin_rows nodes nt s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM;ht_bin_rows;ht_bin_node;READ_COMPONENT_COMPOSE]);;

let ht_abs_body_spec =
 `!pc stack ra nodes nt types x y z k (limit:int32) work es bits table leaf n p g var n' p'.
    ht_abs_space pc stack nodes nt work /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    ht_bin_leaves leaf /\ ht_bin_varleaf leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
          read RIP s = word(pc+115) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes32 (word_add stack (word 8))) s = k /\
          read (memory :> bytes32 (word_add stack (word 12))) s = limit /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work /\
          ht_bin_types types table (val limit) s /\
          ht_bin_graph es bits table (val limit) leaf n p g (ht_bin_rows nodes nt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\
           ht_abs_result es bits table (val limit) leaf n' p' g nodes nt x y z t))
     (ht_bin_preserve (ht_abs_writes stack work nodes nt z))`;;

let HT_ABS_BODY = prove
 (ht_abs_body_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (LABEL_TAC "entry" o CONJUNCT2 o REWRITE_RULE[ht_bin_graph] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_bin_graph`)) THEN
  ht_bin_fields `x:int32` [`head:int32`;`vx:int32`;`tx:int32`;`fx:int64`] THEN
  ht_bin_fields `y:int32` [`uy:int32`;`vy:int32`;`ty:int32`;`fy:int64`] THEN
  FIRST_ASSUM (MP_TAC o SPEC `ht_abs_index k` o MATCH_MP HT_BIN_TYPES_ANY) THEN
  DISCH_THEN (X_CHOOSE_THEN `op:int32` (X_CHOOSE_THEN `i:int32`
    (X_CHOOSE_THEN `j:int32` STRIP_ASSUME_TAC))) THEN
  HT_BIN_CHAIN_TAC (INST [`i:int32`,`a:int32`;`j:int32`,`b:int32`] (SPEC_ALL HT_BIN_ABS_TEST)) THENL
   [HT_BIN_UNCHANGED_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP HT_BIN_TEST_KEEP)) THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC; MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_SIMP_TAC[HT_BIN_PRESERVE_ZERO]] THEN
  UNDISCH_TAC `ht_abs_ok k limit op i j tx ty head` THEN
  REWRITE_TAC[ht_abs_ok] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bin_type_row table (ht_abs_index k) (word 4) tx ty` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  W (fun (asl,_) -> X_CHOOSE_THEN `name:string` (X_CHOOSE_THEN `a:ht_plain_type` ASSUME_TAC)
     (ht_bin_resolve HT_BIN_VARLEAF asl)) THEN
  MP_TAC (INST [`val(limit:int32)`,`limit:num`] (SPEC_ALL HT_ABS_INSERT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC TRUTH;FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [HT_BIN_HAVE HT_BIN_PRESERVE_NIL THEN
    ASM_SIMP_TAC[SPECL [`nodes:int64`;`nt:int64`;`s:x86state`;`u:x86state`] HT_BIN_ROWS_EQUAL] THEN HT_BIN_UNCHANGED_TAC;
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[WORD_NE_10] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ht_abs_result] THEN MAP_EVERY EXISTS_TAC [`name:string`;`a:ht_plain_type`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]]);;
