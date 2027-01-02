(* The ordinary checker packs every node in one 16-byte row, with the
   type ID in a parallel array. A node insertion may modify one row and
   one ID. The old graph, including both live intervals, survives. *)
needs "../../proof/bin_graph.ml";;

let ht_bin_outside = new_definition
 `ht_bin_outside writes s t <=>
    (!a. ALL (nonoverlapping (a,4)) writes ==>
       read (memory :> bytes32 a) t = read (memory :> bytes32 a) s) /\
    (!a. ALL (nonoverlapping (a,8)) writes ==>
       read (memory :> bytes64 a) t = read (memory :> bytes64 a) s)`;;

(* As in protect.ml, compute the frame from the actual MAYCHANGE list.
   Use sized reads so clients can use the equations without conversion. *)
let ht_bin_frame th writes =
  let frame = rand(snd(dest_imp(concl(SPEC_ALL th)))) in
  let statement = vsubst [frame,`frame:x86state->x86state->bool`;
      writes,`writes:(int64#num)list`]
     `!s t. frame s t ==> ht_bin_outside writes s t` in
  GEN_ALL(prove(statement,
    REWRITE_TAC[ht_bin_outside;ht_bin_index;ht_bin_slot;ADD_CLAUSES;ALL;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
    W(fun (asl,_) ->
      let ths = map snd asl in
      CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
        (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC));;

let HT_BIN_APPLY_FRAME = ht_bin_frame HT_BIN_APPLY
 `[(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]`;;

let ht_bin_tables = new_definition
 `ht_bin_tables (nodes:int64) (nt:int64) <=>
    nonoverlapping (nodes,2147483648) (nt,536870912)`;;

let HT_BIN_NODE_DISJOINT = prove
 (`!nodes nt z j. ht_bin_tables nodes nt /\ ~(j = z) /\
      val (z:int32) < 134217728 /\ val (j:int32) < 134217728
      ==> ALLPAIRS nonoverlapping
        [(ht_bin_index nt j,4);(ht_bin_slot nodes j 0,4);
         (ht_bin_slot nodes j 4,4);(ht_bin_slot nodes j 8,8)]
        [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]`,
  REWRITE_TAC[ht_bin_tables;ht_bin_index;ht_bin_slot;ALLPAIRS;ALL;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(j:int32) + 1 <= val(z:int32) \/ val z + 1 <= val j`
    DISJ_CASES_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a+1 <= b \/ b+1 <= a <=> ~(a = b)`;VAL_EQ] THEN
    ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_BIN_KEEP_ROW = prove
 (`!nodes nt z s t j u v k f.
    ht_bin_tables nodes nt /\ ~(j = z) /\
    val (z:int32) < 134217728 /\ val (j:int32) < 134217728 /\
    ht_bin_outside [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] s t /\
    ht_bin_rows nodes nt s j u v k f
    ==> ht_bin_rows nodes nt t j u v k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`z:int32`;`j:int32`] HT_BIN_NODE_DISJOINT) THEN
  ASM_REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_outside;ht_bin_rows;ht_bin_node]) THEN
  ASM_SIMP_TAC[ht_bin_rows;ht_bin_node]);;

let HT_BIN_KEEP_LIVE = prove
 (`!nodes nt z s t n p n' p'.
    ht_bin_tables nodes nt /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_outside [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] s t
    ==> !j u v k f. ht_bin_live 1 n p j /\ ht_bin_rows nodes nt s j u v k f
                    ==> ht_bin_rows nodes nt t j u v k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_BIN_KEEP_ROW THEN MAP_EVERY EXISTS_TAC [`z:int32`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_FRESH) THEN
  ASM_MESON_TAC[HT_BIN_LIVE;ht_bin_fresh]);;

(* Attach a state invariant to an instruction proof. Unlike an invariant
   preserved literally across a call, the logical graph grows on success. *)
let HT_BIN_UPDATE = prove
 (`!step (P:A->bool) Q C I R.
    ensures step P Q C /\
    (!s t. I s /\ C s t /\ Q t ==> R t)
    ==> ensures step (\s. P s /\ I s) R C`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "run") ASSUME_TAC) THEN
  GEN_TAC THEN STRIP_TAC THEN REMOVE_THEN "run" (MP_TAC o SPEC `s:A`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;
