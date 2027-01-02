(* The shared-function shortcut and the capacity-checked descent have
   different continuations. The shortcut consumes no pair stack space. *)
needs "../../proof/bin_match_route.ml";;
needs "../../proof/bin_alpha_form.ml";;

let HT_MT_AGREE = prove
 (`!pc K ctx work st mask path b i j u v x y s.
    ht_mt_branch pc K ctx work st mask path b i j u v x y s
    ==> ht_alpha_agree u v`,
  REWRITE_TAC[ht_mt_branch;ht_alpha_agree] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MT_APP = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j l r x y f s goal.
    ht_mt_branch pc K ctx work st mask path b i j
       (word_or l (word 1610612736)) (word_or r (word 1610612736)) x y s /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes r 8)) t = f) /\
    val j < 134217728 /\ val l < 134217728 /\ val r < 134217728 /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. ht_mt_at pc K ctx work st mask path b x y t /\ r = l /\ word_and f mask = word 0
         ==> eventually x86 goal t) /\
    (!t. ht_mt_at pc K ctx work st mask (CONS (x,y) path) b l r t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_mt_branch` (MP_TAC o REWRITE_RULE[ht_mt_branch]) THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN STRIP_TAC THEN ht_mt_unpack THEN
  HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nodes:int64`;`ctx:int64`] @ ht_mt_ij @ ht_mt_lr @
     ht_mt_xy @ [`mask:int64`;`f:int64`;ht_mt_depth]) HT_MATCH_APP_SHORT) THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_HAVE THENL
   [FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC o check(is_conj o concl)) THEN
    SUBGOAL_THEN `ht_mt_at pc K ctx work st mask path b x y u` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ht_mt_at];ALL_TAC] THEN
    SUBGOAL_THEN `word_and (f:int64) mask = word 0` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[WORD_AND_SYM] THEN FIRST_ASSUM ACCEPT_TAC;ht_mt_finish];
    ht_mt_apply HT_MT_PUSH (ht_mt_data @ ht_mt_ij @ ht_mt_lr @ ht_mt_xy @
      [`u:x86state`;`goal:x86state->bool`])]);;

let HT_MT_ABS = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j l r x y f s goal.
    ht_mt_branch pc K ctx work st mask path b i j (ht_seek_mark l) (ht_seek_mark r) x y s /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes l 8)) t = f) /\
    val l < 134217728 /\ val r < 134217728 /\
    (!t. ht_mt_at pc K ctx work st mask path (ht_mb_pass b l f) x y t /\ r = l
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_mt_branch` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mt_branch;CONJUNCT1 HT_SEEK_MARK]) THEN
  SUBGOAL_THEN `(r:int32) = l` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o AP_TERM `ht_seek_low` o check
     (fun th -> concl th = `ht_seek_mark r = ht_seek_mark l`)) THEN ASM_SIMP_TAC[HT_SEEK_MARK];ALL_TAC] THEN
  FIRST_ASSUM (fun c -> MATCH_MP_TAC(SPECL (ht_mt_data @ [`ht_seek_mark l`] @ ht_mt_xy @
     [`f:int64`] @ ht_mt_end) (MATCH_MP HT_MT_PASS c))) THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN FIRST_X_ASSUM (MP_TAC o check
    (fun th -> is_forall(concl th) && can (find_term ((=) `ht_mt_at`)) (concl th))) THEN
  ASM_SIMP_TAC[]);;
