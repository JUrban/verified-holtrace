(* The complete 464-byte constructor, including its private search.
   The operand words x and w and the type word k with its keep bit are untrusted.
   Bounds on the two allocation cursors come from the live graph. *)
needs "../../proof/bin_abs_body.ml";;

let ht_abs_frame = new_definition
 `ht_abs_frame stack work nodes nt n p x w =
    ht_bin_preserve (if ht_bin_allowed n p x w
                     then ht_abs_writes stack work nodes nt (ht_bin_dest n p w)
                     else [])`;;

let ht_bin_abs_spec =
 `!pc stack ra nodes nt types (x:int32) (w:int32) (n:int32) (p:int32)
    k (limit:int32) work es bits table leaf g var.
    ht_abs_space pc stack nodes nt work /\ ht_bin_leaves leaf /\ ht_bin_varleaf leaf /\
    ht_bin_labels (ht_bin_live 1 (val n) (val p)) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx w;word_join p n] s /\
          read (memory :> bytes32 (word_add stack (word 8))) s = k /\
          read (memory :> bytes32 (word_add stack (word 12))) s = limit /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work /\
          ht_bin_types types table (val limit) s /\
          ht_bin_graph es bits table (val limit) leaf (val n) (val p) g (ht_bin_rows nodes nt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\ ht_bin_allowed n p x w /\
           ht_abs_result es bits table (val limit) leaf (ht_bin_next_n n w) (ht_bin_next_p p w)
             g nodes nt x (ht_bin_arg w) (ht_bin_dest n p w) t))
     (ht_abs_frame stack work nodes nt n p x w)`;;

let HT_BIN_ABS = prove
 (ht_bin_abs_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_BIN_ABS_PARTS THEN
  HT_BIN_CHAIN_TAC (SPEC_ALL HT_BIN_GUARD_RAW) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `ht_bin_allowed n p x w` THEN
  ASM_REWRITE_TAC[ht_abs_frame;GSYM ht_bin_dest] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_BIN_GUARD_KEEP)) THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph] o
     check (fun th -> fst(strip_comb(concl th)) = `ht_bin_graph`)) THEN
  MP_TAC (SPECL [`n:int32`;`p:int32`;`x:int32`;`w:int32`;`g:int32->ht_plain_tm`]
    HT_BIN_ALLOWED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (INST [`val(n:int32)`,`n:num`;`val(p:int32)`,`p:num`;
                `ht_bin_next_n n w`,`n':num`;`ht_bin_next_p p w`,`p':num`;
                `ht_bin_arg w`,`y:int32`;`ht_bin_dest n p w`,`z:int32`] (SPEC_ALL HT_ABS_BODY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [HT_BIN_HAVE HT_BIN_PRESERVE_NIL THEN
    ASM_SIMP_TAC[SPECL [`nodes:int64`;`nt:int64`;`s:x86state`;`u:x86state`] HT_BIN_ROWS_EQUAL] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_types]) THEN
    REWRITE_TAC[ht_bin_types] THEN HT_BIN_UNCHANGED_TAC;
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]]);;
