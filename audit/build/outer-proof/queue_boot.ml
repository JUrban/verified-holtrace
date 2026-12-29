(* The pending opcode and theorem count start at zero. Stack saves and
   the two verified dispatchers now leave only ht_claim_contract to prove. *)
needs "../outer-proof/queue_control.ml";;

let ht_queue_boot = new_definition
 `ht_queue_boot a bs layout pc stack classes areas <=>
    ht_boot a bs layout pc stack classes /\
    ht_queue_place layout pc (word_sub stack (word 24)) classes /\
    nonoverlapping (word_sub stack (word 32),32) (word(pc+4904),LENGTH ht_fixed_mc) /\
    ht_room_for (FST layout) areas a bs`;;

let ht_aux_pending = new_definition
 `ht_aux_pending layout stack aux <=>
    ht_other_stable layout (word_sub stack (word 24)) aux /\
    (!s t q body ps. ht_drive_init_frame stack s t ==>
       aux (q,body,ht_initial) ps s ==> aux (q,body,ht_initial) ps t) /\
    (!s t st bs c xs rest st' a unary.
       ht_queue_effect (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) s t /\
       ht_fixed_tag (val c) unary /\ ht_take_record bs = SOME(c,xs,rest) /\
       ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
       aux (a,bs,st) [] s ==>
       aux (word_add a (word(2 + LENGTH xs)),rest,st') [] t)`;;

let HT_STASH_INITIAL = prove
 (`!ctx s. read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word 0 ==>
    ht_stash ctx ht_initial [] s`,
  REWRITE_TAC[ht_stash;ht_initial;LENGTH;ARITH;option_DISTINCT] THEN SIMP_TAC[]);;

let HT_QUEUE_BOOT_STATE = prove
 (`!a bs layout pc stack classes areas aux s.
    ht_queue_boot a bs layout pc stack classes areas /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
    (!body. bs = APPEND ht_magic body ==>
          aux (word_add a (word 11),body,ht_initial) [] s)
    ==> !body. bs = APPEND ht_magic body ==>
          ht_queue_aux layout pc areas aux (word_add a (word 11),body,ht_initial) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_queue_boot;ht_queue_aux;ht_room_for] THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;HT_HEADER_LENGTH;LE_REFL] THEN
    ASM_MESON_TAC[LENGTH_APPEND;HT_HEADER_LENGTH];
    EXISTS_TAC `[]:(num#num)list` THEN ASM_SIMP_TAC[HT_STASH_INITIAL]]);;

let HT_QUEUE_BOOT_FRAME = prove
 (`!a bs layout pc stack classes areas aux.
    ht_queue_boot a bs layout pc stack classes areas /\ ht_aux_pending layout stack aux ==>
    !s t q body. ht_drive_init_frame stack s t ==>
       ht_queue_aux layout pc areas aux (q,body,ht_initial) s ==>
       ht_queue_aux layout pc areas aux (q,body,ht_initial) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_queue_boot;ht_queue_place;ALL;ht_aux_pending;ht_queue_aux] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_PROTECTED) THEN
  SUBGOAL_THEN `bytes_loaded t (word(pc+4904)) ht_fixed_mc /\
                ht_stash ctx ht_initial ps t` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_QUEUE_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub stack (word 32):int64,32)]`] THEN
    ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ps:(num#num)list` THEN ASM_MESON_TAC[]);;

let HT_QUEUE_SAVED_STABLE = prove
 (`!layout pc stack classes aux ra b x y.
    ht_queue_place layout pc (word_sub stack (word 24)) classes /\
    ht_aux_pending layout stack aux ==>
    ht_queue_stable (FST layout) (word_sub stack (word 24)) aux (ht_drive_saved stack ra b x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_queue_place;ht_aux_pending;ht_queue_stable;ALL] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_queue_effect))) THEN
    REWRITE_TAC[GSYM ht_qwrites] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ht_qwrites]) THEN ASM_MESON_TAC[HT_QUEUE_KEEP_SAVED];
    ASM_MESON_TAC[]]);;

