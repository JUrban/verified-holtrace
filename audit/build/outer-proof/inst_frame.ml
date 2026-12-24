(* The S/T queue may replace its old pair buffer. Code, tables and
   the two immutable buffer parameters remain fixed. *)
needs "../outer-proof/inst_link.ml";;

let ht_i_fixed = new_definition
 `ht_i_fixed pc ctx classes base cap s <=>
    ht_static pc classes s /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
    bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
    read (memory :> bytes64 (word_add ctx (word 288))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 296))) s = word cap`;;

let ht_i_code_clear = new_definition
 `ht_i_code_clear pc (ctx:int64) classes writes <=>
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ALL (nonoverlapping (word(pc+5422),LENGTH ht_sub_mc)) writes /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 288),16)) writes`;;

let HT_I_FIXED_WORDS = prove
 (`!ctx writes s t.
    ht_protected writes s t /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 288),16)) writes ==>
    read (memory :> bytes64 (word_add ctx (word 144))) t =
      read (memory :> bytes64 (word_add ctx (word 144))) s /\
    read (memory :> bytes64 (word_add ctx (word 288))) t =
      read (memory :> bytes64 (word_add ctx (word 288))) s /\
    read (memory :> bytes64 (word_add ctx (word 296))) t =
      read (memory :> bytes64 (word_add ctx (word 296))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let protect,regions = CONJ_PAIR th in
    let get h i = SPEC i (REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS (CONJ protect h))) in
    let a,b = CONJ_PAIR regions in
    MAP_EVERY MP_TAC [get a `0`;get b `0`;get b `8`]) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let HT_I_FIXED_KEEP = prove
 (`!pc ctx classes base cap writes s t.
    ht_i_code_clear pc ctx classes writes /\ ht_protected writes s t /\
    ht_i_fixed pc ctx classes base cap s ==> ht_i_fixed pc ctx classes base cap t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_fixed;ht_i_code_clear;bytes_loaded;GSYM ht_input] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_KEEP_STATIC];ASM_MESON_TAC[HT_PROTECTED_INPUT];
    ASM_MESON_TAC[HT_PROTECTED_INPUT];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  ASM_MESON_TAC[HT_I_FIXED_WORDS]);;

let HT_I_TYPE_COUNT = prove
 (`!layout pc stack classes us vs s.
    ht_place layout pc stack classes /\ ht_decls layout us vs s ==>
    LENGTH us < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 104))) s = word(LENGTH us)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_place;ht_space;ht_decls;ht_types_store;
              ht_type_fields;ht_entries;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_sq_place = new_definition
 `ht_sq_place pool layout pc stack classes base cap cells ends room limit code <=>
    let ctx = FST layout in
    let sp = word_sub stack (word 8) in
    let writes = ht_sq_writes sp ctx base cap in
    ht_place layout pc stack classes /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub sp (word 104),104))
       [(word(pc+5422),LENGTH ht_sub_mc);(classes,512)] /\
    ALL (nonoverlapping (base,8*cap))
       [(word(pc+5422),LENGTH ht_sub_mc);(classes,512);(word_sub sp (word 104),112)] /\
    ALL (nonoverlapping (ctx,312))
       [(word(pc+5422),LENGTH ht_sub_mc);(base,8*cap);(word_sub sp (word 104),112)] /\
    ALL (nonoverlapping (word_add ctx (word 176),8)) writes /\
    ALL (nonoverlapping (stack,32)) writes /\
    ht_link_clear pool layout writes /\
    ht_i_code_clear pc ctx classes writes /\
    ht_proof_clear ctx (pc+568) cells ends room limit code writes`;;

let HT_SQ_INPUT = prove
 (`!layout stack base cap areas a bs c xs rest.
    ht_cursor layout stack a bs /\
    ht_room_for (FST layout) (ht_i_areas (FST layout) base cap areas) a bs /\
    ht_take_record bs = SOME(c,xs,rest) ==>
    LENGTH xs < 2 EXP 64 - 1 /\
    nonoverlapping (word_sub (word_sub stack (word 8)) (word 104),104)
                   (word_add a (word 1),LENGTH xs) /\
    nonoverlapping (base,8*cap) (word_add a (word 1),LENGTH xs) /\
    ht_cursor layout stack (word_add a (word(2 + LENGTH xs))) rest /\
    ht_room_for (FST layout) (ht_i_areas (FST layout) base cap areas)
                (word_add a (word(2 + LENGTH xs))) rest /\
    ALL (nonoverlapping (word_add a (word(2 + LENGTH xs)),LENGTH rest))
      (ht_sq_writes (word_sub stack (word 8)) (FST layout) base cap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MATCH_MP HT_CURSOR_RECORD (CONJ th h)))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     ASSUME_TAC(MATCH_MP HT_ROOM_FOR_TAIL (CONJ th h)))) THEN
  ASM_REWRITE_TAC[ht_sq_writes;ALL] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_cursor;ht_room_for;ht_i_areas;ht_scratch;ALL;
                               HT_TAKE_RECORD;HT_TAKE_LINE]) THEN
  REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN `1 + LENGTH(xs:byte list) <= LENGTH(bs:byte list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  ABBREV_TAC `ctx:int64 = FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)` THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC));;

let HT_I_DECLS_KEEP = prove
 (`!pool layout writes tys tms s t.
    ht_link_clear pool layout writes /\ ht_protected writes s t /\ ht_decls layout tys tms s ==>
    ht_decls layout tys tms t`,
  REWRITE_TAC[GSYM HT_KNOWN_EMPTY;ht_link_clear] THEN MESON_TAC[HT_KNOWN_KEEP]);;

let HT_SQ_PRESERVE = prove
 (`!pool layout pc stack classes base cap cells ends room limit code s t tys tms db ns pending a bs q rest.
    ht_sq_place pool layout pc stack classes base cap cells ends room limit code /\
    ht_sq_effect (word_sub stack (word 8)) (FST layout) base cap s t /\
    ht_i_fixed pc (FST layout) classes base cap s /\
    ht_decls layout tys tms s /\ ht_linked pool layout tys tms s /\
    ht_proof_aux (FST layout) (pc+568) cells ends room limit code (a,bs,tys,tms,db,ns,pending) [] s /\
    ALL (nonoverlapping (q,LENGTH rest))
      (ht_sq_writes (word_sub stack (word 8)) (FST layout) base cap) /\
    ht_tail_span q rest s ==>
    ht_i_fixed pc (FST layout) classes base cap t /\
    ht_decls layout tys tms t /\ ht_linked pool layout tys tms t /\
    ht_proof_aux (FST layout) (pc+568) cells ends room limit code (a,bs,tys,tms,db,ns,pending) [] t /\
    ht_tail_span q rest t /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) t =
      read (memory :> bytes64 (word_add (FST layout) (word 176))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sq_place;LET_DEF;LET_END_DEF;ht_sq_effect;ht_tail_span] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_I_FIXED_KEEP]; ASM_MESON_TAC[HT_I_DECLS_KEEP]; ASM_MESON_TAC[HT_LINK_KEEP];
    ASM_MESON_TAC[HT_PROOF_KEEP]; ASM_MESON_TAC[HT_PROTECTED_INPUT];
    RULE_ASSUM_TAC(REWRITE_RULE[ht_protected;bytes64;READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]]);;

let HT_SQ_STASH = prove
 (`!ctx tys tms db ns pending ps s t k x r args pairs.
    ht_stash ctx (tys,tms,db,ns,pending) ps s /\
    read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
    (k = 83 \/ k = 84) /\
    read (memory :> bytes64 (word_add ctx (word 176))) t =
      read (memory :> bytes64 (word_add ctx (word 176))) s /\
    ht_queued ctx k x 0 t /\ ht_saved_rule tys tms (LENGTH db) k x 0 pairs r /\
    ht_advance (CONS k args) (tys,tms,db,ns,NONE) = SOME(tys,tms,db,ns,SOME r)
    ==> ht_advance (CONS k args) (tys,tms,db,ns,pending) = SOME(tys,tms,db,ns,SOME r) /\
        ht_stash ctx (tys,tms,db,ns,SOME r) pairs t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "stash")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "op") STRIP_ASSUME_TAC))) THEN
  USE_THEN "stash" (MP_TAC o MATCH_MP HT_STASH_WAIT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_stash;option_DISTINCT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_stash];ASM_MESON_TAC[ht_stash];
    MAP_EVERY EXISTS_TAC [`k:num`;`x:num`;`0`;`r:ht_rule`] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "op" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[ARITH]]);;
