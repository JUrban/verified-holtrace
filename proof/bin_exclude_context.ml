(* The alpha path lives outside both scratch areas. The candidate side
   of every binder must point to a live variable in the graph. *)
needs "../../proof/bin_exclude_search.ml";;

let ht_ex_live = new_definition
 `ht_ex_live (live:int32->bool) path <=>
    ALL (\h:int32#int32#int64. bit 31 (FST(SND h)) ==> live (ht_seek_low(FST(SND h)))) path`;;

let ht_ex_safe = new_definition
 `ht_ex_safe var path t <=>
    ALL (\h:int32#int32#int64. bit 31 (FST(SND h)) ==>
         !x a. var x a = ht_seek_low(FST(SND h)) ==> ~ht_seek_free t x a) path`;;

let HT_EX_SAFE = prove
 (`!g var path env. ht_alpha_env g var path env ==>
     !t. ht_ex_safe var path t ==>
       !y a. MEM (y,a) (MAP SND env) ==> ~ht_view_free y a (ht_plain_view t)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_alpha_env_INDUCT THEN
  REWRITE_TAC[ht_ex_safe;ALL;MEM;MAP;PAIR_EQ;ht_seek_free] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_SEEK_MARK]);;

let HT_EX_PATH = prove
 (`!base path ws s t.
    ht_alpha_path base path s /\ LENGTH path <= 134217728 /\
    ht_bin_preserve ws s t /\ ALL (nonoverlapping (base,2147483648)) ws
    ==> ht_alpha_path base path t`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_alpha_path;LENGTH] THEN
  X_GEN_TAC `h:int32#int32#int64` THEN X_GEN_TAC (mk_var("tail",ht_alpha_list)) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tail:(int32#int32#int64)list) < 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `!off n. off + n <= 16 ==>
     ALL (nonoverlapping (ht_alpha_slot base (ht_alpha_pos(LENGTH(tail:(int32#int32#int64)list))) off,n)) ws`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_alpha_slot] THEN
    MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `2147483648` THEN
    ASM_SIMP_TAC[HT_ALPHA_DEPTH;LT_IMP_LE] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[ARITH;LT_IMP_LE]);;

let ht_ex_context = new_definition
 `ht_ex_context pc stack nodes base work (v:int32) bits live g var K <=>
    ht_ex_space pc stack nodes work /\
    ALL (nonoverlapping (base,2147483648)) (ht_abs_scratch stack work) /\
    live v /\ ht_seek_ids live g var /\
    (!j. live j ==> val j < 134217728) /\ (!j. live j ==> ~(j = word 0)) /\
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_exclude_mc /\
       read RSP s = stack /\ read RDI s = nodes /\ read RSI s = word_zx v /\ read R9 s = work /\
       ht_seek_store nodes bits live g var s) /\
    (!s t. K s /\ ht_ex_keep stack work s t ==> K t)`;;

let HT_EX_CONTEXT = prove
 (`!pc stack nodes base work v bits live g var s.
    ht_ex_space pc stack nodes work /\
    ALL (nonoverlapping (base,2147483648)) (ht_abs_scratch stack work) /\
    live v /\ ht_seek_ids live g var /\
    (!j. live j ==> val j < 134217728) /\ (!j. live j ==> ~(j = word 0)) /\
    bytes_loaded s (word pc) ht_bin_exclude_mc /\ ht_seek_store nodes bits live g var s
    ==> ht_ex_context pc stack nodes base work v bits live g var
          (ht_cp_state stack nodes (word_zx v) work s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_ex_context;ht_cp_state] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_EX_MEMORY THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_ex_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_PRESERVE_JOIN]]);;

let ht_ex_frame th =
  let e = concl(SPEC_ALL th) in
  let frame = rand(if is_imp e then rand e else e) in
  GEN_ALL(prove(vsubst [frame,`frame:x86state->x86state->bool`]
     `!stack work s t. frame s t ==> ht_ex_keep stack work s t /\
        read R10 t = read R10 s /\ read R11 t = read R11 s`,
     REWRITE_TAC[ht_ex_keep;ht_abs_scratch] THEN HT_BIN_PRESERVE_TAC));;

let HT_EX_LOOKUP_FRAME = ht_ex_frame HT_EX_LOOKUP;;
let HT_EX_EMPTY_FRAME = ht_ex_frame HT_EX_EMPTY;;

let HT_EX_STEP_FRAME = prove
 (`!stack work s t.
    (MAYCHANGE [RIP;R8;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_ex_keep stack work s t /\ read R10 t = read R10 s`,
  REWRITE_TAC[ht_ex_keep;ht_abs_scratch] THEN HT_BIN_PRESERVE_TAC);;

let HT_EX_CLEAR = prove
 (`!bits live g var i f v.
    ht_seek_ids live g var /\ live v /\ ~(i = word 0) /\ ht_bin_filter bits (g i) f /\
    ht_seek_clear (ht_seek_query bits var f (word 0) i) var [] (g v)
    ==> !x a. var x a = i ==> ~ht_seek_free (g v) x a`,
  REWRITE_TAC[ht_seek_ids] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`bits:string->ht_plain_type->num`;`var:string->ht_plain_type->int32`;
          `x:string`;`a:ht_plain_type`;`f:int64`;`(g:int32->ht_plain_tm) v`] HT_BIN_NOT_FREE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_EX_READ = prove
 (`!nodes bits live g var s i.
   ht_seek_store nodes bits live g var s /\ live i
   ==> ?f. read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = f /\ ht_bin_filter bits (g i) f`,
  REWRITE_TAC[ht_seek_store;ht_seek_row] THEN MESON_TAC[]);;

let HT_EX_CONTINUE = prove
 (`!pc stack nodes base work v bits live g var K path s t.
    ht_ex_context pc stack nodes base work v bits live g var K /\
    K s /\ ht_ex_keep stack work s t /\ ht_alpha_path base path s /\ LENGTH path <= 134217728
    ==> K t /\ ht_alpha_path base path t`,
  REWRITE_TAC[ht_ex_context] THEN MESON_TAC[HT_EX_PATH;ht_ex_keep]);;
