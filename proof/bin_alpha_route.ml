(* The visit has four continuations. It may fail, discharge a shared
   node, compare leaves, or descend into a matching pair of constructors. *)
needs "../../proof/bin_alpha_stack.ml";;

let ht_alpha_branch = new_definition
 `ht_alpha_branch pc K work path mask (i:int32) (j:int32) (u:int32) v s <=>
    ht_alpha_have K work path mask s /\
    read RIP s = word(pc + (if bit 31 u then 133 else 89)) /\
    read R11 s = word_zx u /\ read RDX s = word_zx (v:int32) /\
    read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4`;;

let ht_alpha_in = new_definition
 `ht_alpha_in pc K work path mask (i:int32) (j:int32) s <=>
    ht_alpha_have K work path mask s /\ read RIP s = word(pc+27) /\
    read RDX s = word_zx i /\ read RCX s = word_zx j /\ read RAX s = word_shl (word_zx i) 4`;;

let HT_ALPHA_K = prove
 (`!pc nodes nt work K path mask s.
     ht_alpha_context pc nodes nt work K /\ ht_alpha_have K work path mask s ==>
     K s /\ bytes_loaded s (word pc) ht_bin_alpha_mc /\
     read RDI s = nodes /\ read RSI s = nt /\ read R8 s = work /\
     read R9 s = ht_alpha_pos(LENGTH path) /\ read R10 s = mask /\
     LENGTH path <= 134217728 /\ ht_alpha_path work path s`,
  REWRITE_TAC[ht_alpha_context;ht_alpha_have] THEN MESON_TAC[]);;

let HT_ALPHA_K_STEP = prove
 (`!pc nodes nt work K s t.
    ht_alpha_context pc nodes nt work K /\ K s /\ ht_alpha_regs s t ==> K t`,
  REWRITE_TAC[ht_alpha_context] THEN MESON_TAC[]);;

let HT_ALPHA_BEGIN = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path mask i j flags s goal.
    ht_alpha_at pc K work path mask i j s /\
    (!u. K u ==> read (memory :> bytes64 (ht_bin_slot nodes i 8)) u = flags) /\
    (!t. ht_alpha_done pc K work path mask t /\ j = i /\ word_and flags mask = word 0
         ==> eventually x86 goal t) /\
    (!t. ht_alpha_in pc K work path mask i j t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_alpha_at] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "skip") (LABEL_TAC "test")))) THEN
  HT_BIN_HAVE HT_ALPHA_K THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`i:int32`;`j:int32`;`flags:int64`;
                           `mask:int64`;ht_alpha_depth] HT_ALPHA_TEST) THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_HAVE THENL
   [REMOVE_THEN "skip" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_done];
    REMOVE_THEN "test" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_in]]);;

let HT_ALPHA_ROUTE = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path mask i j u v s goal.
    ht_alpha_in pc K work path mask i j s /\ val i < 134217728 /\ val j < 134217728 /\
    (!r. K r ==> read (memory :> bytes32 (ht_bin_slot nodes i 0)) r = u) /\
    (!r. K r ==> read (memory :> bytes32 (ht_bin_slot nodes j 0)) r = v) /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. val u < 1610612736 /\ ht_alpha_done pc K work path mask t /\
         ht_alpha_scan path i j ==> eventually x86 goal t) /\
    (!t. ~(val u < 1610612736) /\ ht_alpha_agree u v /\ LENGTH path < 134217728 /\
         ht_alpha_branch pc K work path mask i j u v t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_in] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_ALPHA_K THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
                           `mask:int64`;ht_alpha_depth] HT_ALPHA_INSPECT) THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN ASM_SIMP_TAC[HT_ALPHA_DEPTH;
    ARITH_RULE `2*k < 268435456 <=> k < 134217728`] THEN
  ASM_CASES_TAC `val(u:int32) < 1610612736` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_HAVE THEN
    ht_alpha_context_tac HT_ALPHA_SCAN_LEAF
     [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`r:x86state`;
      `goal:x86state->bool`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_K_STEP THEN ASM_MESON_TAC[]] THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_HAVE THEN
  SUBGOAL_THEN `bytes_loaded r (word pc) ht_bin_alpha_mc` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_alpha_context;ht_alpha_have];ALL_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
    `mask:int64`;ht_alpha_depth] HT_ALPHA_TAG) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [HT_BIN_HAVE HT_ALPHA_HAVE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_branch];
    ASM_MESON_TAC[HT_ALPHA_K_STEP;ht_alpha_have]]);;
