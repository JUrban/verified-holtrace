(* The first call can only write scratch. The second may extend the
   canonical type table as well. *)
needs "../../proof/ajoin_space.ml";;

let ht_aj_frame = new_definition
 `ht_aj_frame layout stack buf arr k s t <=>
    read RBX t = read RBX s /\ ht_protected (ht_aj_writes layout stack buf arr k) s t`;;

let HT_AJ_PUSH_KEEP = prove
 (`!stack s t. ht_aj_push stack s t ==> read RBX t = read RBX s /\
    ht_protected [(word_sub stack (word 16),16)] s t`,
  REWRITE_TAC[ht_aj_push] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  CONJ_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_AJ_CALL_KEEP = prove
 (`!stack s t. ht_aj_call stack s t ==>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\ read R14 t = read R14 s /\
    ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_aj_call] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AJ_RETURN_KEEP = prove
 (`!s t. ht_aj_return s t ==> read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R14 t = read R14 s /\ read R12 t = read R12 s /\ read R11 t = read R11 s /\
    read RAX t = read RAX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_aj_return] THEN HT_READ_FRAME_TAC);;

let HT_AJ_TRANS = prove
 (`!layout stack buf arr k s t u. ht_aj_frame layout stack buf arr k s t /\
    ht_aj_frame layout stack buf arr k t u ==> ht_aj_frame layout stack buf arr k s u`,
  REWRITE_TAC[ht_aj_frame;ht_protected] THEN MESON_TAC[]);;

let HT_AJ_RETURN_FRAME = prove
 (`!layout stack buf arr k s t. ht_aj_return s t ==> ht_aj_frame layout stack buf arr k s t`,
  REWRITE_TAC[ht_aj_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_AJ_RETURN_KEEP) THEN ASM_REWRITE_TAC[]);;

let HT_AJ_PRE_FRAME = prove
 (`!layout stack buf arr k s t. read RBX t = read RBX s /\
    (ht_protected [(word_sub stack (word 16),16)] s t \/
     ht_protected (ht_ai_writes (word_sub stack (word 16)) buf k) s t \/
     ht_protected [(word_sub stack (word 8),8)] s t) ==>
    ht_aj_frame layout stack buf arr k s t`,
  REPEAT GEN_TAC THEN STRIP_ASSUME_TAC (SPEC_ALL HT_AJ_STACK) THEN
  REWRITE_TAC[ht_aj_frame] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SUBWRITES_FRAME THEN FIRST_ASSUM (fun h ->
   let w = hd(snd(strip_comb(concl(check (fun h -> fst(strip_comb(concl h)) = `ht_protected`) h)))) in
   EXISTS_TAC w) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SUBWRITES_TRANS THEN EXISTS_TAC `ht_aj_work stack buf arr k` THEN
  ASM_REWRITE_TAC[ht_aj_writes] THEN REWRITE_TAC[ht_subwrites;ALL_APPEND] THEN MESON_TAC[]);;

let HT_AJ_PARAM_FRAME = prove
 (`!layout stack buf arr k n s t. n <= k /\ ht_pa_frame layout (word_sub stack (word 8)) arr n s t ==>
    ht_aj_frame layout stack buf arr k s t`,
  REWRITE_TAC[ht_pa_frame;ht_claim_regs;ht_aj_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SUBWRITES_FRAME THEN
  EXISTS_TAC `ht_pa_writes layout (word_sub stack (word 8)) arr n` THEN
  ASM_SIMP_TAC[HT_AJ_PARAMS_FRAME]);;

let HT_AJ_LIVE = prove
 (`!pc stack ra a bs tbl ctx layout buf arr k s t.
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    bytes_loaded s (word pc) ht_ajoin_mc /\ read (memory :> bytes64 stack) s = ra /\
    ht_aj_frame layout stack buf arr k s t ==>
    bytes_loaded t (word pc) ht_ajoin_mc /\ read (memory :> bytes64 stack) t = ra`,
  REWRITE_TAC[ht_aj_site;ht_aj_frame;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`ht_aj_writes layout stack buf arr k`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_AJOIN_EXEC]);;

let ht_aj_after = new_definition
 `ht_aj_after layout stack arr k =
    CONS (word_sub stack (word 3145808),3145808)
      (CONS (arr:int64,8*k) (ht_chn_writes layout (word_sub stack (word 32))))`;;

let HT_AJ_AFTER = prove
 (`!layout stack arr k s t.
    ht_protected [(word_sub stack (word 8),8)] s t \/ read memory t = read memory s \/
    (?n. n <= k /\ ht_pa_frame layout (word_sub stack (word 8)) arr n s t)
    ==> ht_protected (ht_aj_after layout stack arr k) s t`,
  REWRITE_TAC[ht_aj_after;ht_pa_frame;ht_pa_writes;ht_pa_vector;ht_av_writes;ALL_APPEND;
    ht_protected;ALL;WORD_RULE
      `word_sub (word_sub (x:int64) (word 8)) (word 24) = word_sub x (word 32)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC]);;

let HT_AJ_AFTER_ROWS = prove
 (`!pc stack a bs tbl ctx layout buf arr k i zs fields s t.
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    i + LENGTH zs <= LENGTH bs /\ LENGTH fields <= k /\
    ht_ds_rows (word_add a (word i)) zs fields buf s /\
    ht_protected (ht_aj_after layout stack arr k) s t ==>
    ht_ds_rows (word_add a (word i)) zs fields buf t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC
    [`[(word_add a (word i):int64,LENGTH(zs:byte list));(buf:int64,16*LENGTH(fields:string list))]`;
     `ht_aj_after layout stack arr k`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_aj_work;ht_aj_writes;PAIRWISE;ALLPAIRS;ALL_APPEND;ALL] o
    GEN_REWRITE_RULE I [ht_aj_site]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
    ASM_REWRITE_TAC[ht_aj_after;ALL];
    ONCE_REWRITE_TAC[WORD_RULE `(buf:int64) = word_add buf (word 0)`] THEN
    MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `16*k` THEN ASM_REWRITE_TAC[ht_aj_after;ALL;WORD_ADD_0] THEN
    REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC]]);;
