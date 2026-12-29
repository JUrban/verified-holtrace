(* The loop tracks unread spans for all mutable auxiliary storage. *)
needs "../outer-proof/stash.ml";;

let HT_TERM_COUNT = prove
 (`!layout pc stack classes us vs s.
    ht_place layout pc stack classes /\ ht_decls layout us vs s ==>
    LENGTH vs < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH vs)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_place;ht_space;ht_decls;ht_terms_store;
              ht_term_fields;ht_entries;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_queue_place = new_definition
 `ht_queue_place layout pc stack classes <=>
    ht_place layout pc stack classes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) (ht_scratch layout stack) /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),32)) (ht_regions layout) /\
    ALL (nonoverlapping (FST layout,184))
       [(word_sub stack (word 224),256);(word pc,LENGTH ht_drive_mc);
        (word(pc+229),LENGTH ht_dispatch_mc);(word(pc+4904),LENGTH ht_fixed_mc);(classes,512)]`;;

let ht_room_for = new_definition
 `ht_room_for (ctx:int64) areas (a:int64) bs <=>
    ALL (nonoverlapping (a,LENGTH(bs:byte list))) (CONS (word_add ctx (word 152),32) areas)`;;

let HT_ROOM_FOR_TAIL = prove
 (`!ctx:int64. !areas. !a:int64. !bs c xs rest.
    ht_room_for ctx areas a bs /\ ht_take_record bs = SOME(c,xs,rest) ==>
    ht_room_for ctx areas (word_add a (word(2 + LENGTH xs))) rest`,
  REWRITE_TAC[ht_room_for;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CURSOR_SUB THEN
  EXISTS_TAC `LENGTH(bs:byte list)` THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN ARITH_TAC);;

let ht_queue_aux = new_definition
 `ht_queue_aux (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num) pc areas aux (a:int64,bs,st) s <=>
    ht_room_for (FST layout) areas a bs /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
    ?ps. ht_stash (FST layout) st ps s /\ aux (a,bs,st) ps s`;;

let HT_QUEUE_KEEP = prove
 (`!pc ctx st ps s t writes.
    ht_protected writes s t /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ALL (nonoverlapping (word_add ctx (word 152),32)) writes /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\ ht_stash ctx st ps s ==>
    bytes_loaded t (word(pc+4904)) ht_fixed_mc /\ ht_stash ctx st ps t`,
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MESON_TAC[HT_PROTECTED_INPUT;HT_STASH_MEMORY]);;

let HT_QUEUE_SPILL = prove
 (`!layout pc stack classes s t.
    ht_queue_place layout pc stack classes /\ ht_drive_frame stack s t ==>
    !st ps. bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
             ht_stash (FST layout) st ps s ==>
             bytes_loaded t (word(pc+4904)) ht_fixed_mc /\
             ht_stash (FST layout) st ps t`,
  REWRITE_TAC[ht_queue_place;ht_scratch;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DRIVE_PROTECTED) THEN
  MATCH_MP_TAC HT_QUEUE_KEEP THEN EXISTS_TAC `s:x86state` THEN EXISTS_TAC `[(word_sub stack (word 16):int64,16)]` THEN
  ASM_REWRITE_TAC[ALL] THEN ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_QUEUE_WRAPPED = prove
 (`!layout pc stack classes s t.
    ht_queue_place layout pc stack classes /\
    ht_wrapper_frame layout (word_sub stack (word 8)) s t ==>
    !st ps. bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
             ht_stash (FST layout) st ps s ==>
             bytes_loaded t (word(pc+4904)) ht_fixed_mc /\
             ht_stash (FST layout) st ps t`,
  REWRITE_TAC[ht_queue_place;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_WRAPPER_PROTECTED) THEN
  MATCH_MP_TAC HT_QUEUE_KEEP THEN EXISTS_TAC `s:x86state` THEN EXISTS_TAC `ht_scratch layout stack` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_scratch;ALL] THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN NONOVERLAPPING_TAC);;

let ht_other_stable = new_definition
 `ht_other_stable layout stack aux <=>
    (!ps. ht_advances layout stack (\q. aux q ps)) /\
    (!s t. ht_drive_frame stack s t ==> !q ps. aux q ps s ==> aux q ps t)`;;

let HT_QUEUE_AUX_STABLE = prove
 (`!layout pc stack classes areas aux.
    ht_queue_place layout pc stack classes /\ ht_other_stable layout stack aux ==>
    ht_aux_stable layout stack (ht_queue_aux layout pc areas aux)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_aux_stable;ht_other_stable] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place")
     (CONJUNCTS_THEN2 (LABEL_TAC "wrap") (LABEL_TAC "drive"))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_advances;ht_queue_aux] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "wrap" (MP_TAC o SPECL
       [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
        `bs:byte list`;`c:byte`;`xs:byte list`;`rest:byte list`;`a:int64`;`s:x86state`] o
       REWRITE_RULE[ht_advances] o SPEC `ps:(num#num)list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `prior:num->type->bool`
      (X_CHOOSE_THEN `old:num->term->bool` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frame") STRIP_ASSUME_TAC) THEN
    USE_THEN "place" (fun p -> USE_THEN "frame" (fun f ->
      ASSUME_TAC(MATCH_MP HT_QUEUE_WRAPPED (CONJ p f)))) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HT_ROOM_FOR_TAIL];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    EXISTS_TAC `ps:(num#num)list` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HT_STASH_DECL];ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "frame") THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[ht_queue_aux] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "place" (fun p -> USE_THEN "frame" (fun f ->
      ASSUME_TAC(MATCH_MP HT_QUEUE_SPILL (CONJ p f)))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    EXISTS_TAC `ps:(num#num)list` THEN ASM_MESON_TAC[]]);;
