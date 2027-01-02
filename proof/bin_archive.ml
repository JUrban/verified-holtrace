(* The abstract database can retain earlier proven facts. Every live
   slot must point to a fact in it, including its set of hypotheses.
   A persistent theorem can survive resetting all three nurseries. *)
needs "../../proof/bin_sentence.ml";;

let ht_bh_perm = new_definition
 `ht_bh_perm h <=> h = word 0 \/ ht_bin_pers(if bit 31 h then ht_seek_low h else h)`;;

let ht_bh_at = new_definition
 `ht_bh_at sets h (ids:int32 list) <=>
    if h = word 0 then ids = []
    else if bit 31 h then ids = [ht_seek_low h] /\ h = ht_seek_mark (ht_seek_low h)
    else sets h ids /\ (ht_bin_pers h ==> ALL ht_bin_pers ids)`;;

let HT_BH_EMPTY = prove
 (`!sets ids. ht_bh_at sets (word 0) ids <=> ids = []`,
  REWRITE_TAC[ht_bh_at]);;

let HT_BH_ONE = prove
 (`!sets i ids. val i < 134217728 ==> (ht_bh_at sets (ht_seek_mark i) ids <=> ids = [i])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ht_seek_mark i = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_seek_mark] THEN CONV_TAC WORD_BLAST;ASM_SIMP_TAC[ht_bh_at;HT_SEEK_MARK]]);;

let HT_BH_PERM = prove
 (`!sets h ids. ht_bh_at sets h ids /\ ht_bh_perm h ==> ALL ht_bin_pers ids`,
  REWRITE_TAC[ht_bh_at;ht_bh_perm] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `h:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `bit 31 (h:int32)` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[ALL]);;

let ht_bt_perm = new_definition
 `ht_bt_perm l r h <=> ht_bin_pers l /\ (r = word 0 \/ ht_bin_pers r) /\ ht_bh_perm h`;;

let ht_bt_record = new_definition
 `ht_bt_record db live g sets i l r h ids <=>
    ht_bt_legal live g l r /\ ht_bh_legal live g ids /\ ht_bh_at sets h ids /\
    (ht_bin_pers i ==> ht_bt_perm l r h) /\
    db (ht_bh_forms g ids) (ht_bt_sentence g l r)`;;

let ht_bt_archive = new_definition
 `ht_bt_archive db live g sets m q rows <=>
    ht_bin_bounds 0 m q /\ !i. ht_bin_live 0 m q i ==>
       ?l r h ids. rows i l r h /\ ht_bt_record db live g sets i l r h ids`;;

let HT_BT_EMPTY = prove
 (`!db live g sets rows. ht_bt_archive db live g sets 0 4194304 rows`,
  REWRITE_TAC[ht_bt_archive;ht_bin_bounds;ht_bin_live;LET_ANTISYM;ARITH]);;

let HT_BT_MORE = prove
 (`!db live g sets i l r h ids db' next f sets'.
    ht_bt_record db live g sets i l r h ids /\
    (!u v. db u v ==> db' u v) /\ ht_bb_growth live g next f /\
    (!a xs. ht_bh_at sets a xs ==> ht_bh_at sets' a xs)
    ==> ht_bt_record db' next f sets' i l r h ids`,
  REWRITE_TAC[ht_bt_record] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BT_AGREE THEN HT_BIN_HAVE HT_BH_AGREE THEN ASM_SIMP_TAC[]);;

let HT_BT_GROW = prove
 (`!db live g sets m q rows db' next f sets' later.
    ht_bt_archive db live g sets m q rows /\
    (!u v. db u v ==> db' u v) /\ ht_bb_growth live g next f /\
    (!a xs. ht_bh_at sets a xs ==> ht_bh_at sets' a xs) /\
    (!i l r h. ht_bin_live 0 m q i /\ rows i l r h ==> later i l r h)
    ==> ht_bt_archive db' next f sets' m q later`,
  REWRITE_TAC[ht_bt_archive] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 0 m q i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BT_MORE THEN
  MAP_EVERY EXISTS_TAC [`db:(ht_view_tm->bool)->ht_view_tm->bool`;`live:int32->bool`;
      `g:int32->ht_plain_tm`;`sets:int32->int32 list->bool`] THEN ASM_REWRITE_TAC[]);;

let HT_BT_RETAIN = prove
 (`!db n p g sets i l r h ids next.
    ht_bin_bounds 1 n p /\ ht_bin_pers i /\
    ht_bt_record db (ht_bin_live 1 n p) g sets i l r h ids /\
    (!a xs. ht_bh_perm a /\ ht_bh_at sets a xs ==> ht_bh_at next a xs)
    ==> ht_bt_record db (ht_bin_live 1 1 p) g next i l r h ids`,
  REWRITE_TAC[ht_bt_record;ht_bt_perm] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_RESET) THEN
  SUBGOAL_THEN `ht_bh_perm h /\ ALL ht_bin_pers ids` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_BH_PERM];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_bt_legal;ht_bh_legal;GSYM ALL_MEM]) THEN
  REWRITE_TAC[ht_bt_legal;ht_bh_legal] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `r:int32 = word 0` THEN FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_BT_RESET = prove
 (`!db n p g sets m q rows next.
    ht_bin_bounds 1 n p /\ ht_bt_archive db (ht_bin_live 1 n p) g sets m q rows /\
    (!a xs. ht_bh_perm a /\ ht_bh_at sets a xs ==> ht_bh_at next a xs)
    ==> ht_bt_archive db (ht_bin_live 1 1 p) g next 0 q rows`,
  REWRITE_TAC[ht_bt_archive] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIN_RESET) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int32` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_bin_live 0 m q i`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BT_RETAIN THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`sets:int32->int32 list->bool`] THEN ASM_REWRITE_TAC[]);;
