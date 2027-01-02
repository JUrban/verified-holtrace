(* The header comparison under a lambda is exact. The two binder IDs
   therefore refer to one typed variable, even if the body contains an
   unrelated active variable with the same filter bit. *)
needs "../../proof/bin_match_rows.ml";;

let ht_mt_sem =
 [`st:int32`;`mask:int64`;`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;
  `live:int32->bool`;`g:int32->ht_plain_tm`;ht_mt_path_arg;`b:ht_match_book`];;

let ht_mt_call s = [s;`goal:x86state->bool`];;

let HT_MT_BINDERS = prove
 (`!g l r n m a b.
    (g:int32->ht_plain_tm) l = HVarM (ht_user n) a /\ g r = HVarM (ht_user m) b /\ r = l
    ==> m = n /\ b = a`,
  MESON_TAC[injectivity "ht_plain_tm";HT_NAMESPACES]);;

let HT_MT_DESCEND = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask es bits live g path b var table i j p q u v x y s goal.
    ht_mt_rows nodes nt es bits mask live g var table K /\
    (!k. live k ==> val k < 134217728) /\ live i /\ live j /\
    ht_seek_form live g var (ht_mt_walk pc K ctx work st mask es bits live g) i p u x /\
    ht_seek_form live g var (\k t. T) j q v y /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    ht_mb_valid es bits mask live g b /\ ~(val u < 1610612736) /\
    ht_mt_branch pc K ctx work st mask path b i j u v x y s /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    ht_mt_retry pc K ctx st mask es bits live g b goal /\
    ht_mt_ok pc K ctx work st mask es bits live g path b p q goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_AGREE THEN
  W (fun (asl,_) -> DISJ_CASES_THEN2
    (X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32`
     (X_CHOOSE_THEN `n:string` (X_CHOOSE_THEN `m:string`
      (X_CHOOSE_THEN `a:ht_plain_type` (X_CHOOSE_THEN `d:ht_plain_type` STRIP_ASSUME_TAC))))))
    (ht_bin_resolve HT_ALPHA_FORMS asl)) THEN
  MAP_EVERY (fun k -> SUBGOAL_THEN (subst [k,`i:int32`] `val(i:int32) < 134217728`)
     ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC]) (ht_mt_ij @ ht_mt_lr) THEN
  MAP_EVERY (fun z -> FIRST_X_ASSUM (SUBST_ALL_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = z)))
   [`p:ht_plain_tm`;`q:ht_plain_tm`;`u:int32`;`v:int32`] THENL
   [ht_mt_take `r:int32` `ur:int32` `vr:int32` `tr:int32` `fr:int64` THEN
    ht_mt_apply HT_MT_APP (ht_mt_data @ ht_mt_ij @ ht_mt_lr @ ht_mt_xy @ [`fr:int64`] @ ht_mt_end) THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL
     [ht_mt_apply HT_MT_SHORT
        (ht_mt_sem @ ht_mt_lr @ ht_mt_xy @ [`fr:int64`] @ ht_mt_call `t:x86state`);
      ht_mt_apply HT_MT_BOTH (ht_mt_sem @ ht_mt_lr @ ht_mt_xy @ ht_mt_call `t:x86state`)];
    ht_mt_take `l:int32` `ul:int32` `vl:int32` `tl:int32` `fl:int64` THEN
    ht_mt_apply HT_MT_ABS (ht_mt_data @ ht_mt_ij @ ht_mt_lr @ ht_mt_xy @ [`fl:int64`] @ ht_mt_end) THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    MP_TAC (SPECL [`g:int32->ht_plain_tm`;`l:int32`;`r:int32`;`n:string`;`m:string`;
       `a:ht_plain_type`;`d:ht_plain_type`] HT_MT_BINDERS) THEN
    ANTS_TAC THENL [ht_mt_done_tac;DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
    ht_mt_apply HT_MT_UNDER (ht_mt_sem @ [`l:int32`] @ ht_mt_xy @
      [`n:string`;`a:ht_plain_type`;`fl:int64`] @ ht_mt_call `t:x86state`)]);;

let HT_MT_KNOWN = prove
 (`!es bits mask live g b i j.
    ht_mb_valid es bits mask live g b /\ ht_mb_map b i = j /\ ~(j = word 0)
    ==> ht_mb_match bits mask g b (g i) (g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_MB_VALUE THEN
  MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`live:int32->bool`] THEN ASM_REWRITE_TAC[]);;

let HT_MT_FRESH = prove
 (`!es bits mask live g b table i j u tx ty fx fy.
    ht_mb_valid es bits mask live g b /\ live i /\ live j /\ ~(j = word 0) /\
    (word_ushr (u:int32) 29 = word 1 /\ ~(word_and fx mask = word 0) ==>
         ?n. g i = HVarM (ht_user n) (table (tx:int32)) /\ bit (bits n (table tx)) mask) /\
    ht_bin_filter bits (g j) fy /\ ht_pgood es (g j) (table ty) /\
    word_ushr u 29 = word 1 /\ ~(word_and fx mask = word 0) /\
    ht_mb_map b i = word 0 /\ tx = ty
    ==> ht_mb_extends b (ht_mb_set b i j fy) /\
        ht_mb_valid es bits mask live g (ht_mb_set b i j fy) /\
        ht_mb_match bits mask g (ht_mb_set b i j fy) (g i) (g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_mb_valid es bits mask live g (ht_mb_set b i j fy)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_MB_VALID_SET];ALL_TAC] THEN
  ASM_SIMP_TAC[el 3 (CONJUNCTS HT_MB_EXTENDS)] THEN
  MATCH_MP_TAC HT_MT_KNOWN THEN MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`live:int32->bool`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_mb_set;ht_mb_map]);;

let ht_mt_retry_same = GEN_TAC THEN STRIP_TAC THEN ht_mt_result ht_mt_retry `b:ht_match_book` THEN
  REWRITE_TAC[CONJUNCT1 HT_MB_EXTENDS];;

let HT_MT_WALK = prove
 (`!pc nodes nt ctx work K st mask es bits live g var table.
    ht_mt_context pc nodes nt ctx work K /\ ht_mt_rows nodes nt es bits mask live g var table K /\
    (!k. live k ==> val k < 134217728) /\ (!k. live k ==> ~(k = word 0))
    ==> !p i. live i /\ g i = p ==> ht_mt_walk pc K ctx work st mask es bits live g i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEEK_INDUCT THEN
  X_GEN_TAC `p:ht_plain_tm` THEN STRIP_TAC THEN X_GEN_TAC `i:int32` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  ht_mt_take `i:int32` `u:int32` `x:int32` `tx:int32` `fx:int64` THEN
  SUBGOAL_THEN
   `ht_seek_form live g var (ht_mt_walk pc K ctx work st mask es bits live g) i (g i) u x`
   ASSUME_TAC THENL [MATCH_MP_TAC HT_SEEK_FORM_MORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_mt_walk] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_take `j:int32` `v:int32` `y:int32` `ty:int32` `fy:int64` THEN
  SUBGOAL_THEN `val(i:int32) < 134217728 /\ val(j:int32) < 134217728 /\ ~(j = word 0)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  ht_mt_apply HT_MT_VISIT
    (ht_mt_data @ ht_mt_ij @ ht_mt_uv @ ht_mt_xy @ [`fx:int64`] @ ht_mt_end) THENL
   [ht_mt_retry_same;
    GEN_TAC THEN STRIP_TAC THEN ht_mt_result ht_mt_ok `b:ht_match_book` THEN
    REWRITE_TAC[CONJUNCT1 HT_MB_EXTENDS] THEN MATCH_MP_TAC HT_MB_SKIP THEN
    EXISTS_TAC `fx:int64` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
    ht_mt_apply HT_MT_VAR (ht_mt_data @ ht_mt_ij @
      [`u:int32`;`tx:int32`;`ty:int32`;`fy:int64`] @ ht_mt_call `w:x86state`) THENL
     [ht_mt_retry_same;
      GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_KNOWN THEN ht_mt_result ht_mt_ok `b:ht_match_book` THEN
      REWRITE_TAC[CONJUNCT1 HT_MB_EXTENDS];
      GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_MT_FRESH) THEN
      ANTS_TAC THENL [ht_mt_done_tac;STRIP_TAC] THEN
      ht_mt_result ht_mt_ok `ht_mb_set b i j fy`];
    X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
    ht_mt_apply HT_MT_DESCEND (ht_mt_sem @ [`var:string->ht_plain_type->int32`;
      `table:int32->ht_plain_type`] @ ht_mt_ij @ [`(g:int32->ht_plain_tm) i`;`(g:int32->ht_plain_tm) j`] @
       ht_mt_uv @ ht_mt_xy @ ht_mt_call `w:x86state`)]);;
