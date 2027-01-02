(* Footprints for the traversal. The caller invariant K covers, in
   particular, the saved registers, code and return address. *)
needs "../../proof/bin_build_cursors.ml";;

let ht_bb_zones = new_definition
 `ht_bb_zones (nodes:int64) (nt:int64) (ctx:int64) (ctl:int64) (work:int64) =
     [(nodes,2147483648);(nt,536870912);(ctx,1074069568);(ctl,56);(work,1073741824)]`;;

let ht_bb_layout = new_definition
 `ht_bb_layout pc nodes nt ctx ctl work <=>
    ht_bin_tables nodes nt /\
    ALLPAIRS nonoverlapping [(nodes,2147483648);(nt,536870912)]
       [(ctx,1074069568);(ctl,56);(work,1073741824)] /\
    nonoverlapping (ctx,1074069568) (ctl,56) /\
    nonoverlapping (ctx,1074069568) (work,1073741824) /\
    nonoverlapping (ctl,56) (work,1073741824) /\
    ALL (nonoverlapping (word pc,LENGTH ht_bin_build_mc)) (ht_bb_zones nodes nt ctx ctl work)`;;

let ht_bb_context = new_definition
 `ht_bb_context pc nodes nt ctx ctl work K <=>
    ht_bb_layout pc nodes nt ctx ctl work /\
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_build_mc /\ read RDI s = nodes /\ read RSI s = nt /\
       read RDX s = ctx /\ read R8 s = ctl /\ read R9 s = work) /\
    (!s t. K s /\ ht_bb_keep (ht_bb_zones nodes nt ctx ctl work) s t ==> K t)`;;

let ht_bb_layout_rules = [ht_bb_layout;ht_bin_tables;ht_bb_zones;ALLPAIRS;ALL];;

let HT_BB_SPACE = prove
 (`!pc nodes nt ctx ctl work. ht_bb_layout pc nodes nt ctx ctl work ==>
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (ctx,1074069568) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (ctl,8) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 52),4) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 48),4) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 40),8) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 24),8) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 8),8) /\
    (!i. val i < 134217728 ==> nonoverlapping (ht_bin_slot nodes i 8,8) (ctx,1074069568)) /\
    (!k i. k < 134217728 /\ val i < 134217728 ==>
       ALL (\a. nonoverlapping a (ht_match_pair work (word k) 0,8))
        [(word pc,LENGTH ht_bin_build_mc);(ht_bin_slot nodes i 4,4)])`,
  REWRITE_TAC ht_bb_layout_rules THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[ht_bin_slot;ht_match_pair;HT_MT_DEPTH;ADD_CLAUSES;
               ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_BB_DEST_SPACE = prove
 (`!pc nodes nt ctx ctl work z n p n' p'.
    ht_bb_layout pc nodes nt ctx ctl work /\ ht_bin_fresh 1 n p z n' p' ==>
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_build_mc);(word_add ctx (word 8),8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] /\
    (!j. ht_bin_live 1 n p j ==> ALL (nonoverlapping (ht_bin_slot nodes j 8,8))
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(z:int32) < 134217728` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_fresh]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bb_layout] o check
    (fun th -> fst(strip_comb(concl th)) = `ht_bb_layout`)) THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`nodes:int64`;`nt:int64`;`z:int32`;`j:int32`] HT_BIN_NODE_DISJOINT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[HT_BIN_FRESH;HT_BIN_LIVE];SIMP_TAC[ALLPAIRS]]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE ht_bb_layout_rules) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ALLPAIRS;ALL;ht_bin_index;ht_bin_slot;ADD_CLAUSES] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_BB_PUSH_ZONE = prove
 (`!work k. k < 134217728 ==> !s t.
    ht_bb_push work (word k) s t ==> ht_bb_keep [(work,1073741824)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_bb_push;ht_match_pair;ht_bb_regs;ht_bb_keep;HT_MT_DEPTH;
               ARITH_RULE `k < 134217728 ==> k <= 134217728`] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_PASS_ZONE = prove
 (`!ctx k. k < 16384 ==> !s t.
    ht_bb_pass_frame ctx (word k) s t ==> ht_bb_keep [(ctx,1074069568)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_bb_pass_frame;ht_mm_list;ht_bb_regs;ht_bb_keep;
               HT_MM_LENGTH;ARITH_RULE `k < 16384 ==> k <= 65536`] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_WRITE_ZONE = prove
 (`!nodes nt z. val z < 134217728 ==> !s t.
    ht_bb_write nodes nt z s t ==> ht_bb_keep [(nodes,2147483648);(nt,536870912)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_bb_write;ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let ht_bb_control = new_definition
 `ht_bb_control ctl s t <=>
    ht_bb_depth_frame ctl s t \/ ht_bb_hint_frame ctl s t \/
    ht_bb_cursor_frame ctl 8 s t \/ ht_bb_cursor_frame ctl 24 s t`;;

let HT_BB_CONTROL_ZONE = prove
 (`!ctl s t. ht_bb_control ctl s t ==>
    ht_bb_keep [(ctl,56)] s t /\ ht_bb_keep [(word_add ctl (word 8),48)] s t`,
  REWRITE_TAC[ht_bb_control;TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;FORALL_AND_THM] THEN
  REWRITE_TAC[ht_bb_depth_frame;ht_bb_hint_frame;ht_bb_cursor_frame;ht_bb_regs;ht_bb_keep] THEN
  REPEAT CONJ_TAC THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_ALLOC_ZONE = prove
 (`!ctl s t. ht_bb_alloc ctl s t ==> ht_bb_keep [(ctl,56)] s t`,
  REWRITE_TAC[ht_bb_alloc;ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_PATH_ZONE = prove
 (`!work path ws s t.
    ht_mt_path work path s /\ LENGTH path <= 134217728 /\
    ht_bb_keep ws s t /\ ALL (nonoverlapping (work,1073741824)) ws
    ==> ht_mt_path work path t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_BB_PATH_KEEP) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_match_pair;HT_MT_DEPTH;ADD_CLAUSES;
               ARITH_RULE `a < b /\ b <= 134217728 ==> a <= 134217728`] THEN
  SUBGOAL_THEN `a <= 134217728` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[HT_MT_DEPTH] THEN CONJ_TAC THEN MATCH_MP_TAC HT_BIN_SUBRANGE THEN
  EXISTS_TAC `1073741824` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
