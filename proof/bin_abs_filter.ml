(* The slow path of the abstraction instruction. A negative answer to
   the collision query justifies clearing all bits in the binder mask. *)
needs "../../proof/bin_abs_space.ml";;

(* Resolve the conjuncts of a lemma against the local assumptions,
   trying alternatives if an earlier choice does not fit a later one. *)
let ht_bin_resolve th asl =
  let rec go th =
    if is_imp (snd(strip_forall(concl th))) then
      tryfind (fun (_,a) -> go(MATCH_MP th a)) asl
    else th in
  go (REWRITE_RULE[IMP_CONJ] th);;

let HT_BIN_HAVE th =
  W (fun (asl,_) -> STRIP_ASSUME_TAC (ht_bin_resolve th asl));;

let HT_ABS_CLEAR = prove
 (`!n p g var x y name a bits fy fx.
    ht_seek_ids (ht_bin_live 1 n p) g var /\ ht_bin_live 1 n p x /\
    ht_bin_live 1 n p y /\ g x = HVarM (ht_user name) a /\
    ht_bin_filter bits (g y) fy /\
    ht_seek_clear (ht_seek_query bits var fx x (word 0)) var [] (g y)
    ==> ht_bin_filter bits (HAbsM (ht_user name) a (g y)) (word_and fy (word_not fx))`,
  REWRITE_TAC[ht_seek_ids] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_BIN_HIDE THEN EXISTS_TAC `var:string->ht_plain_type->int32` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[injectivity "ht_plain_tm";HT_NAMESPACES]);;

let HT_ABS_SMALL = prove
 (`!stack work s u. ht_bin_preserve [word_sub stack (word 32),32] s u
                    ==> ht_bin_preserve (ht_abs_scratch stack work) s u`,
  REWRITE_TAC[ht_abs_scratch;ht_bin_preserve;ALL] THEN SIMP_TAC[]);;

let HT_ABS_LARGE = prove
 (`!stack work s u v. ht_bin_preserve [word_sub stack (word 32),32] s u /\
    ht_seek_frame work u v ==> ht_bin_preserve (ht_abs_scratch stack work) s v`,
  REWRITE_TAC[ht_abs_scratch;ht_bin_preserve;ht_seek_frame;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_abs_filter_spec =
 `!pc stack nodes nt x y z fx fy work bits var es table limit leaf n p g name a.
    ht_abs_space pc stack nodes nt work /\ ht_bin_live 1 n p x /\
    ht_bin_live 1 n p y /\ g x = HVarM (ht_user name) a /\
    ht_bin_filter bits (g y) fy /\
    ht_bin_leaves leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\ read RIP s = word(pc+225) /\
          read RSP s = stack /\
          C_ARGUMENTS [nodes;nt;fx;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\t. ?flags. ht_abs_out pc stack nodes nt x y z flags t /\
          ht_bin_filter bits (HAbsM (ht_user name) a (g y)) flags)
     (ht_bin_preserve (ht_abs_scratch stack work))`;;

let HT_ABS_FILTER = prove
 (ht_abs_filter_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_ABS_SEEK_SPACE THEN
  HT_BIN_HAVE HT_BIN_IDS THEN
  MP_TAC (SPEC_ALL HT_BIN_ABS_CALL) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BIN_CALL_KEEP)) THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `work:int64` o MATCH_MP HT_ABS_SMALL) THEN
  HT_BIN_HAVE HT_ABS_MEMORY THEN
  MP_TAC (SPECL [`pc+319`;`word_sub stack (word 32):int64`;`word(pc+246):int64`;
    `nodes:int64`;`nt:int64`;`y:int32`;`fx:int64`;`x:int32`;`word 0:int32`;`work:int64`;
    `bits:string->ht_plain_type->num`;`var:string->ht_plain_type->int32`;
    `es:ht_plain_entry list`;`table:int32->ht_plain_type`;`limit:num`;
    `leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;`n:num`;`p:num`;
    `g:int32->ht_plain_tm`] HT_BIN_GRAPH_SEEK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_abs_saved]) THEN
    ASM_SIMP_TAC[WORD_ZX_0;REWRITE_RULE[IMP_CONJ] HT_BIN_ABS_PARTS];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "answer"))) ASSUME_TAC) THEN
  HT_BIN_HAVE HT_ABS_LARGE THEN HT_BIN_HAVE HT_ABS_MEMORY THEN HT_BIN_HAVE HT_ABS_SAVED THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`x:int32`;
       `y:int32`;`z:int32`;`fx:int64`;`fy:int64`;`read RAX v`] HT_BIN_ABS_BACK) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_seek_frame;C_ARGUMENTS]) THEN
    ASM_SIMP_TAC[WORD_RULE `word_add (word_sub s (word 32)) (word 8):int64 = word_sub s (word 24)`];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_BIN_BACK_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_BIN_PRESERVE_STEP THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "answer" STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `fy:int64`;
    EXISTS_TAC `word_and fy (word_not fx):int64`] THEN
  FIRST_X_ASSUM (MP_TAC o check (fun th -> fst(strip_comb(concl th)) = `ht_abs_out`)) THEN
  ASM_REWRITE_TAC[WORD_ZX_0;WORD_ZX_1;WORD_NE_10] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THENL [MATCH_MP_TAC HT_BIN_KEEP THEN ASM_REWRITE_TAC[];
    HT_BIN_HAVE HT_ABS_CLEAR THEN ASM_REWRITE_TAC[]]);;
