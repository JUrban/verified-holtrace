(* The pending opcode and theorem count start at zero. Stack saves and
   the two verified dispatchers now leave only ht_claim_contract to prove. *)
needs "../../proof/queue_control.ml";;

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

let ht_queue_sound_spec =
 `!use_sets bs a pc stack ra b x y layout classes areas aux h p.
    ht_queue_boot a bs layout pc stack classes areas /\
    ht_aux_pending layout stack aux /\
    ht_claim_contract use_sets pc (word_sub stack (word 24)) (FST layout)
      (ht_ready pc (word_sub stack (word 24)) layout classes (ht_queue_aux layout pc areas aux)
        (ht_drive_saved stack ra b x y))
      (ht_drive_saved stack ra b x y) (h,p)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           (!body. bs = APPEND ht_magic body ==>
                 aux (word_add a (word 11),body,ht_initial) [] s))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_policy_check use_sets (MAP val bs) = SOME(h,p) /\ ht_policy_derives use_sets h p))`;;

let HT_QUEUE_SOUND_BY_POLICY = prove
 (ht_queue_sound_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "boot")
    (CONJUNCTS_THEN2 (LABEL_TAC "pending") (LABEL_TAC "claim"))) THEN
  W(fun (asl,_) ->
    let boot = assoc "boot" asl and pending = assoc "pending" asl in
    let base,other = CONJ_PAIR(REWRITE_RULE[ht_queue_boot] boot) in
    let layout = CONJUNCT1 other in
    let place = CONJUNCT1(REWRITE_RULE[ht_queue_place] layout) in
    let init = MATCH_MP HT_QUEUE_BOOT_FRAME (CONJ boot pending) in
    let stable = SPEC `areas:(int64#num)list` (MATCH_MP HT_QUEUE_AUX_STABLE
      (CONJ layout (CONJUNCT1(REWRITE_RULE[ht_aux_pending] pending)))) in
    let regs = [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] in
    let frame = SPECL regs (MATCH_MP HT_AUX_FRAME (CONJ place stable)) in
    let queue = SPECL regs (MATCH_MP HT_QUEUE_SAVED_STABLE (CONJ layout pending)) in
    let rest = MATCH_MP HT_QUEUE_CONTROL (end_itlist CONJ [layout;frame;queue;assoc "claim" asl]) in
    MP_TAC (MATCH_MP HT_PREFIX_SOUND_BY_POLICY (end_itlist CONJ [base;stable;init;rest]))) THEN
  REWRITE_TAC[hoare] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_QUEUE_BOOT_STATE THEN
  MAP_EVERY EXISTS_TAC [`stack:int64`;`classes:int64`] THEN ASM_REWRITE_TAC[]);;

let HT_QUEUE_SOUND =
  REWRITE_RULE[ht_policy_check;ht_policy_derives] (SPEC `F` HT_QUEUE_SOUND_BY_POLICY);;
let HT_QUEUE_SET_SOUND =
  REWRITE_RULE[ht_policy_check;ht_policy_derives] (SPEC `T` HT_QUEUE_SOUND_BY_POLICY);;
