(* The queue does not change any declaration or any part of the unread input. *)
needs "../outer-proof/state.ml";;

let ht_qwrites = new_definition
 `ht_qwrites (stack:int64) (ctx:int64) =
    [(word_sub (word_sub stack (word 8)) (word 64),64);
     (word_add ctx (word 152),24)]`;;

let HT_QUEUE_KEEP_DECLS = prove
 (`!layout pc stack classes us vs s t.
    ht_queue_place layout pc stack classes /\ ht_decls layout us vs s /\
    ht_protected (ht_qwrites stack (FST layout)) s t ==>
    ht_decls layout us vs t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_decls;ht_queue_place;ht_place;ht_regions;FST;ALL] THEN
  X_GEN_TAC `ctx:int64` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`ht_qwrites (stack:int64) (ctx:int64)`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL] THEN
  REWRITE_TAC[ht_qwrites;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_QUEUE_KEEP_POINTER = prove
 (`!ctx stack s t classes.
    nonoverlapping (ctx,184) (word_sub stack (word 224),256) /\
    ht_protected (ht_qwrites stack ctx) s t /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes ==>
    read (memory :> bytes64 (word_add ctx (word 144))) t = classes`,
  REWRITE_TAC[ht_qwrites;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add ctx (word 144):int64`;`8`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes64;READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]);;

let HT_QUEUE_KEEP_STATIC = prove
 (`!layout pc stack classes s t. ht_queue_place layout pc stack classes /\
    ht_protected (ht_qwrites stack (FST layout)) s t /\ ht_static pc classes s /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc ==>
    ht_static pc classes t /\ bytes_loaded t (word(pc+4904)) ht_fixed_mc`,
  REWRITE_TAC[ht_queue_place;ht_place;ht_scratch;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC;
    REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT] THEN
  MAP_EVERY EXISTS_TAC [`ht_qwrites stack ctx`;`s:x86state`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;GSYM ht_input]) THEN
  ASM_REWRITE_TAC[ALLPAIRS] THEN REWRITE_TAC[ht_qwrites;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_QUEUE_KEEP_SPAN = prove
 (`!layout stack areas a rest s t.
    ht_cursor layout stack a rest /\ ht_room_for (FST layout) areas a rest /\
    ht_protected (ht_qwrites stack (FST layout)) s t /\ ht_input s a rest
    ==> ht_input t a rest`,
  REWRITE_TAC[ht_cursor;ht_room_for;ht_scratch;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN
  MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`ht_qwrites stack ctx`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_qwrites;ALL] THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_QUEUE_KEEP_SAVED = prove
 (`!ctx stack ra b x y s t.
    nonoverlapping (ctx,184) (word_sub (word_sub stack (word 24)) (word 224),256) /\
    ht_protected (ht_qwrites (word_sub stack (word 24)) ctx) s t /\
    ht_drive_saved stack ra b x y s ==> ht_drive_saved stack ra b x y t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_SAVED THEN
  MAP_EVERY EXISTS_TAC [`ht_qwrites (word_sub stack (word 24)) ctx`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_qwrites;ALL] THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;
