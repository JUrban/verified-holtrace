(* The same return word is used twice. The second callee can grow
   the type graph but cannot modify the validated descriptor. *)
needs "../../proof/ainstall_code.ml";;

let ht_al_check = new_definition
 `ht_al_check layout stack buf arr k =
    CONS (word_sub stack (word 8),8) (ht_ck_writes layout (word_sub stack (word 8)) buf arr k)`;;

let ht_al_types = new_definition
 `ht_al_types layout stack =
    CONS (word_sub stack (word 8),8) (ht_at_writes layout (word_sub stack (word 8)))`;;

let ht_al_writes = new_definition
 `ht_al_writes layout stack buf arr k p q =
    APPEND (ht_al_check layout stack buf arr k)
     (APPEND (ht_al_types layout stack) (ht_aw_writes (FST layout) p q))`;;

let ht_al_frame = new_definition
 `ht_al_frame ws s t <=> read RBX t = read RBX s /\ ht_protected ws s t`;;

let HT_AL_JOIN = prove
 (`!ws ys s t u. ht_al_frame ws s t /\ ht_al_frame ys t u ==> ht_al_frame (APPEND ws ys) s u`,
  REWRITE_TAC[ht_al_frame;ht_protected;ALL_APPEND] THEN MESON_TAC[]);;

let HT_AL_DROP = prove
 (`!ws ys s t. ht_al_frame ws s t ==> ht_al_frame (APPEND ws ys) s t`,
  REWRITE_TAC[ht_al_frame;ht_protected;ALL_APPEND] THEN MESON_TAC[]);;

let HT_AL_TAIL = prove
 (`!ws s t u. ht_al_frame ws s t /\ ht_ck_branch t u ==> ht_al_frame ws s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AL_GATE_FRAME) THEN
  REWRITE_TAC[ht_al_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_al_frame;ht_protected;ht_chn_regs;READ_COMPONENT_COMPOSE]) THEN
  ASM_MESON_TAC[]);;

let HT_AL_PUSH = prove
 (`!stack ws s t. ht_nm_frame stack s t ==> ht_al_frame (CONS (word_sub stack (word 8),8) ws) s t`,
  REWRITE_TAC[ht_nm_frame;ht_nm_writes;ht_al_frame;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_AL_CHECK = prove
 (`!layout stack buf arr k s t u.
    ht_nm_frame stack s t /\ ht_ck_frame layout (word_sub stack (word 8)) buf arr k t u
    ==> ht_al_frame (ht_al_check layout stack buf arr k) s u`,
  REWRITE_TAC[ht_nm_frame;ht_nm_writes;ht_ck_frame;ht_al_frame;ht_al_check;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_AL_TYPES = prove
 (`!layout stack s t u.
    ht_nm_frame stack s t /\ ht_at_frame layout (word_sub stack (word 8)) t u
    ==> ht_al_frame (ht_al_types layout stack) s u /\ read RBP u = read RBP s /\
        read R12 u = read R12 s /\ read R13 u = read R13 s`,
  REWRITE_TAC[ht_nm_frame;ht_nm_writes;ht_at_frame;ht_asc_base;
    ht_al_frame;ht_al_types;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_al_clear = new_definition
 `ht_al_clear pc stack ctx rs pin pins ws <=>
    ht_pins_clear pin pins ws /\
    ALLPAIRS nonoverlapping
      (CONS (word pc,2899) (CONS (stack,8) (CONS (word_add ctx (word 376),8)
        (CONS (word_add ctx (word 384),8) (CONS (word_add ctx (word 480),8)
         (CONS (word_add ctx (word 488),8) (CONS (word_add ctx (word 456),24) rs))))))) ws`;;

let ht_al_live = new_definition
 `ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s <=>
    bytes_loaded s (word pc) ht_ainstall_mc /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ ht_aw_live ctx ds tms prior rs p q pin pins mark cap s`;;

let HT_AL_LIVE = prove
 (`!pc stack ra ctx ds tms prior rs p q pin pins mark cap ws s t.
    ht_al_clear pc stack ctx rs pin pins ws /\
    ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
    ht_al_frame ws s t ==>
    ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap t`,
  REWRITE_TAC[ht_al_live;ht_al_clear;ht_al_frame;ALLPAIRS;ht_aw_live;ht_ck_tables] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
  MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;ALLPAIRS;fst HT_AINSTALL_EXEC;HT_BIJ_FOOTPRINT]);;

let HT_AL_ROWS = prove
 (`!a bs buf k ws s t i zs name absn repn vs.
    ALLPAIRS nonoverlapping [(a,LENGTH(bs:byte list));(buf,16*k)] ws /\
    i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
    ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
    ht_al_frame ws s t ==>
    ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf t`,
  REWRITE_TAC[ALLPAIRS;ht_al_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [`[(word_add a (word i):int64,LENGTH(zs:byte list));(buf:int64,16*LENGTH(ht_aj_fields name absn repn vs))]`;
    `ws:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN ASM_REWRITE_TAC[];
    MP_TAC (SPECL [`ws:(int64#num)list`;`buf:int64`;`16*k`;`0`;
      `16*LENGTH(ht_aj_fields name absn repn vs)`] HT_FRAME_SUBRANGE) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;HT_AJ_FIELDS_LENGTH] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;
