(* The two stores are entered only with an in-range count. On return
   the hardware depth is unchanged and the two logical lists have the
   corresponding lengths, with no side condition on unused memory. *)
needs "../../proof/bin_match_save.ml";;

let HT_MT_BOOK = prove
 (`!pc nodes nt ctx work K st mask path b c s t.
    ht_mt_context pc nodes nt ctx work K /\ ht_mt_have K ctx work st mask path b s /\
    ht_mt_saved ctx work s t /\ ht_bin_preserve [(ctx,1074069568)] s t /\
    ht_mm_mem ctx st mask c t /\ read R10 t = word(LENGTH path)
    ==> ht_mt_have K ctx work st mask path c t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN HT_BIN_HAVE HT_MT_PATH_BOOK THEN
  ASM_REWRITE_TAC[ht_mt_have] THEN ASM_MESON_TAC[]);;

let ht_mt_bd = `word(LENGTH(ht_mb_bound b)):int32`;;
let ht_mt_pb = `word(LENGTH(ht_mb_passed b)):int32`;;

let ht_mt_fields = ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]);;

let ht_mt_step th args =
  MP_TAC(SPECL args th) THEN ANTS_TAC THENL [ASM_SIMP_TAC[HT_MM_LENGTH;ARITH_RULE `n < 16384 ==> n <= 65536`;ARITH_RULE `n < 65536 ==> n <= 65536`];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ht_mt_fields THEN ASM_SIMP_TAC[];X_GEN_TAC `t:x86state` THEN STRIP_TAC];;

let ht_mt_write th args mem =
  MP_TAC(SPECL args th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  HT_BIN_HAVE mem THEN HT_BIN_HAVE HT_MT_BOOK THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_mt_done;ht_mt_at];;

let HT_MT_ASSIGN = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j f s goal.
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+255) /\
    read RCX s = word_zx i /\ read R8 s = word_zx j /\
    read R11 s = word_zx (word(LENGTH(ht_mb_bound b)):int32) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes j 8)) t = f) /\
    val i < 134217728 /\ val j < 134217728 /\ ~(j = word 0) /\ LENGTH(ht_mb_bound b) < 65536 /\
    (!t. ht_mt_done pc K ctx work st mask path (ht_mb_set b i j f) t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  ht_mt_step HT_MATCH_SET
    [`pc:num`;`nodes:int64`;`ctx:int64`;`i:int32`;`j:int32`;ht_mt_bd;ht_mt_depth;
     `st:int32`;`f:int64`;`ht_mb_values b`] THEN
  ht_mt_write HT_MT_SET_FRAME
    [`ctx:int64`;`work:int64`;`i:int32`;`LENGTH(ht_mb_bound b)`] HT_MM_MEM_SET);;

let HT_MT_PASS = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b u x y f s goal.
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+335) /\
    read RAX s = word_zx u /\ read RCX s = word_zx (x:int32) /\ read R8 s = word_zx (y:int32) /\
    read R11 s = word_zx (word(LENGTH(ht_mb_passed b)):int32) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low u) 8)) t = f) /\
    val(ht_seek_low u) < 134217728 /\ LENGTH(ht_mb_passed b) < 16384 /\
    (!t. ht_mt_at pc K ctx work st mask path (ht_mb_pass b (ht_seek_low u) f) x y t
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  ht_mt_step HT_MATCH_PASS
    [`pc:num`;`nodes:int64`;`ctx:int64`;`u:int32`;`x:int32`;`y:int32`;ht_mt_pb;ht_mt_depth;
     `f:int64`;`ht_mb_binders b`] THEN
  ht_mt_write HT_MT_PASS_FRAME
    [`ctx:int64`;`work:int64`;`LENGTH(ht_mb_passed b)`] HT_MM_MEM_PASS);;
