(* The name checks only push return addresses. They leave the
   descriptor, manifest and type directory unchanged. *)
needs "../../proof/anames_code.ml";;

let ht_nm_writes = new_definition
 `ht_nm_writes stack = [(word_sub stack (word 8):int64,8)]`;;

let ht_nm_frame = new_definition
 `ht_nm_frame stack s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected (ht_nm_writes stack) s t`;;

let HT_NM_TRANS = prove
 (`!stack s t u. ht_nm_frame stack s t /\ ht_nm_frame stack t u ==> ht_nm_frame stack s u`,
  REWRITE_TAC[ht_nm_frame;ht_protected] THEN MESON_TAC[]);;

let ht_nm_frame_tac defs =
  REWRITE_TAC (ht_nm_frame::ht_nm_writes::defs) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC);;

let HT_NM_CALL_FRAME = prove
 (`!stack s t. ht_nm_call stack s t ==> ht_nm_frame stack s t`,
  ht_nm_frame_tac [ht_nm_call]);;

let HT_NM_GATE_FRAME = prove
 (`!stack s t. ht_nm_gate s t ==> ht_nm_frame stack s t`,
  ht_nm_frame_tac [ht_nm_gate]);;

let HT_NM_PINS_FRAME = prove
 (`!stack s t. ht_an_saved s t ==> ht_nm_frame stack s t /\ read R8 t = read R8 s`,
  REWRITE_TAC[ht_an_saved;ht_nm_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_NM_FRESH_FRAME = prove
 (`!stack s t. ht_tlu_base s t ==> ht_nm_frame stack s t /\ read R8 t = read R8 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_tlu_base;ht_nm_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_NM_INDEX_FRAME = prove
 (`!stack s t.
    (MAYCHANGE [RIP;RSP;RAX;RCX;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]) s t ==>
    ht_nm_frame stack s t /\ read R11 t = read R11 s`,
  ht_nm_frame_tac []);;

let ht_nm_site = new_definition
 `ht_nm_site pc stack ctx buf pin pins ds rs ptr zs fields <=>
    LENGTH (ht_operators ds) < 2 EXP 64 /\ LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    LENGTH(zs:byte list) < 2 EXP 64 /\ ht_pins_clear pin pins (ht_nm_writes stack) /\
    ALLPAIRS nonoverlapping rs (ht_nm_writes stack) /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc:int64,328);(ctx:int64,480);(ptr:int64,LENGTH zs);(buf:int64,16*LENGTH(fields:string list))]`;;

let ht_nm_live = new_definition
 `ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs fields s <=>
    bytes_loaded s (word pc) ht_anames_mc /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read R13 s = buf /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins pin pins s /\ ht_b_directory ctx ds prior rs p i s /\
    ht_ds_rows ptr zs fields buf s`;;

let HT_NM_LIVE = prove
 (`!pc stack ra ctx buf pin pins ds prior rs p i ptr zs fields s t.
    ht_nm_site pc stack ctx buf pin pins ds rs ptr zs fields /\
    ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs fields s /\
    ht_nm_frame stack s t ==>
    ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs fields t`,
  REWRITE_TAC[ht_nm_site;ht_nm_live;ht_nm_frame;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `[(ptr:int64,LENGTH(zs:byte list));(buf:int64,16*LENGTH(fields:string list))]`] THEN
  MAP_EVERY EXISTS_TAC [`ht_nm_writes stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;HT_DS_ROWS_FOOTPRINT;ALLPAIRS;fst HT_ANAMES_EXEC] THEN
  REWRITE_TAC[ht_nm_writes;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;
