(* The name guard reuses the return-address word after the first
   subroutine has returned. All earlier meanings remain live. *)
needs "../../proof/acheck_code.ml";;

let ht_ck_writes = new_definition
 `ht_ck_writes layout stack buf arr k =
    CONS (word_sub stack (word 8),8) (ht_aj_writes layout (word_sub stack (word 8)) buf arr k)`;;

let ht_ck_frame = new_definition
 `ht_ck_frame layout stack buf arr k s t <=>
    read RBX t = read RBX s /\ ht_protected (ht_ck_writes layout stack buf arr k) s t`;;

let HT_CK_TRANS = prove
 (`!layout stack buf arr k s t u.
    ht_ck_frame layout stack buf arr k s t /\ ht_ck_frame layout stack buf arr k t u ==>
    ht_ck_frame layout stack buf arr k s u`,
  REWRITE_TAC[ht_ck_frame;ht_protected] THEN MESON_TAC[]);;

let HT_CK_PUSH = prove
 (`!stack s t. ht_ck_push stack s t ==> ht_nm_frame stack s t`,
  ht_nm_frame_tac [ht_ck_push]);;

let HT_CK_BRANCH = prove
 (`!stack s t. ht_ck_branch s t ==> ht_nm_frame stack s t /\ read R11 t = read R11 s /\
    read memory t = read memory s`,
  ht_nm_frame_tac [ht_ck_branch]);;

let HT_CK_SMALL = prove
 (`!layout stack buf arr k s t. ht_nm_frame stack s t ==> ht_ck_frame layout stack buf arr k s t`,
  REWRITE_TAC[ht_nm_frame;ht_nm_writes;ht_ck_frame;ht_ck_writes;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_CK_AJOIN = prove
 (`!layout stack buf arr k s t. ht_aj_frame layout (word_sub stack (word 8)) buf arr k s t ==>
    ht_ck_frame layout stack buf arr k s t`,
  REWRITE_TAC[ht_aj_frame;ht_ck_frame;ht_ck_writes;ht_protected;ALL] THEN MESON_TAC[]);;

let ht_ck_tables = new_definition
 `ht_ck_tables ctx ds prior rs p mark pin pins s <=>
    read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins pin pins s /\ ht_b_directory ctx ds prior rs p mark s`;;

let ht_ck_clear = new_definition
 `ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit <=>
    LENGTH (bs:byte list) < 2 EXP 64 /\ LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    LENGTH (ht_operators ds) < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,2304);(a,LENGTH bs);(tbl,512);(ctx,480);(buf,16*k)] /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_nm_writes stack) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit) (ht_nm_writes stack) /\
    ht_pins_clear pin pins (ht_ck_writes layout stack buf arr k) /\
    ALLPAIRS nonoverlapping
      (CONS (word pc,2304) (CONS (stack,8) (CONS (word_add ctx (word 376),8)
        (CONS (word_add ctx (word 384),8) (CONS (word_add ctx (word 456),24) rs)))))
      (ht_ck_writes layout stack buf arr k)`;;

let HT_CK_LIVE = prove
 (`!pc stack ra a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit prior p mark s t.
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit /\
    ht_ck_tables ctx ds prior rs p mark pin pins s /\
    bytes_loaded s (word pc) ht_acheck_mc /\ read (memory :> bytes64 stack) s = ra /\
    ht_ck_frame layout stack buf arr k s t ==>
    ht_ck_tables ctx ds prior rs p mark pin pins t /\
    bytes_loaded t (word pc) ht_acheck_mc /\ read (memory :> bytes64 stack) t = ra`,
  REWRITE_TAC[ht_ck_clear;ht_ck_tables;ht_ck_frame;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`;
    MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`ht_ck_writes layout stack buf arr k`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;ALLPAIRS;fst HT_ACHECK_EXEC]);;

let HT_CK_NAMES_SITE = prove
 (`!pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit i zs fields.
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit /\
    i + LENGTH zs <= LENGTH bs /\ LENGTH fields <= k ==>
    ht_nm_site (pc+11) stack ctx buf pin pins ds rs (word_add a (word i)) zs fields`,
  REWRITE_TAC[ht_ck_clear;ht_nm_site;ht_pins_clear;ht_ck_writes;ht_nm_writes;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC;
    REWRITE_TAC[GSYM ALLPAIRS_MEM;MEM] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALLPAIRS_MEM;MEM]) THEN ASM_MESON_TAC[]]);;

let HT_CK_KNOWN = prove
 (`!stack layout prior old tys tms s t.
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_nm_writes stack) /\
    ht_nm_frame stack s t /\ ht_known prior old layout tys tms s ==>
    ht_known prior old layout tys tms t`,
  REWRITE_TAC[ht_nm_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC [`ht_regions layout`;`ht_nm_writes stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT]);;

let HT_CK_PROOF = prove
 (`!stack ctx cells ends room limit tms db s t.
    ALLPAIRS nonoverlapping (ht_proof_regions ctx cells ends room limit) (ht_nm_writes stack) /\
    ht_nm_frame stack s t /\ ht_proof_store ctx cells ends room limit tms db s ==>
    ht_proof_store ctx cells ends room limit tms db t`,
  REWRITE_TAC[ht_nm_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC [`ht_proof_regions ctx cells ends room limit`;`ht_nm_writes stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_STORE_FOOTPRINT]);;
