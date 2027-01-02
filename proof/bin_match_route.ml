(* Dispatch reads the candidate header only on the two non-leaf
   branches. On a binder mismatch, even below an application, transfer
   control directly to the return-2 instruction. *)
needs "../../proof/bin_match_var.ml";;

let ht_mt_branch = new_definition
 `ht_mt_branch pc K ctx work st mask path b i j u v x y s <=>
    ht_mt_have K ctx work st mask path b s /\
    (if bit 31 u then
       v = u /\ read RIP s = word(pc+335) /\
       read RAX s = word_zx u /\ read RCX s = word_zx (x:int32) /\ read R8 s = word_zx (y:int32) /\
       read R11 s = word_zx (word(LENGTH(ht_mb_passed b)):int32) /\
       LENGTH(ht_mb_passed b) < 16384
     else ~(val v < 1610612736) /\ ~bit 31 v /\ read RIP s = word(pc+87) /\
       read R11 s = word_shl (word_zx (i:int32)) 4 /\ read R8 s = word_shl (word_zx (j:int32)) 4 /\
       read RCX s = word_zx (ht_seek_low u) /\ read RAX s = word_zx (ht_seek_low v))`;;

let ht_mt_uv = [`u:int32`;`v:int32`];;

let HT_MT_ROUTE = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j u v x y s goal.
    ht_mt_have K ctx work st mask path b s /\
    read RIP s = word(pc+(if bit 31 u then 306 else 51)) /\ read RAX s = word_zx u /\
    read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 0)) t = v) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. K t /\ ht_mm_mem ctx st mask b t /\ read RIP t = word(pc+227) ==> eventually x86 goal t) /\
    (!t. ht_mt_branch pc K ctx work st mask path b i j u v x y t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  ASM_CASES_TAC `bit 31 (u:int32)` THENL
   [HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nodes:int64`;`ctx:int64`] @ ht_mt_ij @ ht_mt_uv @
       ht_mt_xy @ [ht_mt_pb;ht_mt_depth]) HT_MATCH_CHECK_PASS) THENL
     [ht_mt_fields THEN ASM_SIMP_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN
    SUBGOAL_THEN `val(word(LENGTH(ht_mb_passed b)):int32) = LENGTH(ht_mb_passed b)` SUBST1_TAC THENL
     [ht_mt_fields THEN MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `(u:int32) = v` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN STRIP_TAC THENL
       [HT_BIN_HAVE HT_MT_HAVE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[ht_mt_branch] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ht_mt_failure];
      STRIP_TAC THEN HT_BIN_HAVE HT_MT_READ THEN HT_BIN_HAVE HT_MT_EMPTY_FRAME THEN ht_mt_finish];
    HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nodes:int64`] @ ht_mt_ij @ ht_mt_uv @
       [ht_mt_depth]) HT_MATCH_APP_TAG) THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THENL
     [ht_mt_failure;
      HT_BIN_HAVE HT_MT_HAVE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ht_mt_branch] THEN ASM_MESON_TAC[]]]);;

let HT_MT_VISIT = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j u v x y f s goal.
    ht_mt_at pc K ctx work st mask path b i j s /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 0)) t = u) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes i 8)) t = f) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 0)) t = v) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. K t /\ ht_mm_mem ctx st mask b t /\ read RIP t = word(pc+227) ==> eventually x86 goal t) /\
    (!t. ht_mt_done pc K ctx work st mask path b t /\ j = i /\ word_and f mask = word 0
         ==> eventually x86 goal t) /\
    (!t. ht_mt_have K ctx work st mask path b t /\ read RIP t = word(pc+193) /\
         read RCX t = word_zx i /\ read R8 t = word_zx j /\ read RAX t = word_zx u /\
         ~(word_and f mask = word 0) /\ val u < 1610612736 ==> eventually x86 goal t) /\
    (!t. ht_mt_branch pc K ctx work st mask path b i j u v x y t /\ ~(val u < 1610612736)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_mt_at] THEN
  STRIP_TAC THEN ht_mt_unpack THEN
  HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nodes:int64`;`ctx:int64`] @ ht_mt_ij @
      [`mask:int64`;`f:int64`;`u:int32`;ht_mt_depth]) HT_MATCH_VISIT) THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN ASM_CASES_TAC `word_and (f:int64) mask = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(j:int32) = i` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ht_mt_retain THENL
     [SUBGOAL_THEN `ht_mt_done pc K ctx work st mask path b w` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ht_mt_done];ht_mt_finish];ht_mt_finish];
    ASM_CASES_TAC `val(u:int32) < 1610612736` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    HT_BIN_HAVE HT_MT_HAVE THENL
     [ht_mt_finish;
      ht_mt_apply HT_MT_ROUTE (ht_mt_data @ ht_mt_ij @ ht_mt_uv @ ht_mt_xy @
          [`w:x86state`;`goal:x86state->bool`]) THEN GEN_TAC THEN DISCH_TAC THEN ht_mt_finish]]);;
