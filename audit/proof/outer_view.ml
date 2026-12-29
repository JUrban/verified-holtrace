(* A qualified declaration changes the term store and a definition
   claim changes the archive. Both preserve the static code, names,
   substitution packet, and caller's saved registers. *)
needs "../../proof/outer_plain.ml";;

let ht_outer_cursor = new_definition
 `ht_outer_cursor stack layout classes cells ends room limit pool base cap lb lc lh ids u xs <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    ht_cursor layout body u xs /\
    ht_room_for ctx (ht_slash_writes sp ctx lb lc lh ids) u xs /\
    ht_room_for ctx (ht_i_areas ctx base cap (ht_ic_areas sp ctx cells ends room limit pool)) u xs`;;

let ht_outer_base = new_definition
 `ht_outer_base pc stack ctx classes base cap lb lc lh ids ra b x y ns pending ps s <=>
    ht_static pc classes s /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
    ht_ev_save pc ctx lb lc lh ids (ht_drive_saved stack ra b x y) ns s /\
    bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
    bytes_loaded s (word((pc+568)+5422)) ht_claims_mc /\
    bytes_loaded s (word((pc+568)+6054)) ht_target_mc /\
    bytes_loaded s (word((pc+568)+6439)) (APPEND ht_ready_mc ht_ten_tail) /\
    ht_i_hold ctx pc base cap
      (word 0,[],[],[],[],ns,pending) ps s`;;

let HT_OUTER_CURSOR = prove
 (`!stack layout classes cells ends room limit pool base cap lb lc lh ids u input c xs more.
    ht_outer_cursor stack layout classes cells ends room limit pool base cap lb lc lh ids u input /\
    ht_take_record input = SOME(c,xs,more) ==>
    ht_outer_cursor stack layout classes cells ends room limit pool base cap lb lc lh ids (word_add u (word(2 + LENGTH xs))) more /\
    ht_cursor layout (word_sub stack (word 24)) (word_add u (word 1)) xs /\ LENGTH xs < 2 EXP 64 - 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_cursor;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun r -> STRIP_ASSUME_TAC (MATCH_MP HT_CURSOR_RECORD (CONJ h r)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_ROOM_FOR_TAIL THEN
  MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[]);;

let ht_outer_view_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs tys tms db ns pending s.
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs (tys,tms,db,ns,pending) s <=>
    ht_outer_cursor stack layout classes cells ends room limit pool base cap lb lc lh ids u xs /\
    ht_linked pool layout tys tms s /\
    ht_proof_store (FST layout) cells ends room limit tms db s /\
    (?ps. ht_outer_base pc stack (FST layout) classes base cap lb lc lh ids ra b x y ns pending ps s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s)`;;

let HT_OUTER_VIEW = prove
 (ht_outer_view_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_plain;ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;ht_ready;ht_exports_of;
    ht_queue_aux;ht_link_aux;ht_i_aux;ht_i_hold;ht_proof_aux;ht_outer_cursor;ht_outer_base] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `ps:(num#num)list` THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [FIRST_ASSUM (fun h -> MP_TAC(REWRITE_RULE[ht_linked]
        (check (fun th -> fst(strip_comb(concl th)) = `ht_linked`) h))) THEN
      MESON_TAC[HT_KNOWN_DECLS];
      EXISTS_TAC `ps:(num#num)list` THEN ASM_REWRITE_TAC[]]]);;

let ht_outer_base_clear = new_definition
 `ht_outer_base_clear pc stack ctx classes base cap lb lc lh ids writes <=>
    ALL (nonoverlapping (word_sub stack (word 24),32)) writes /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes /\
    ALL (nonoverlapping (word_add ctx (word 144),8)) writes /\
    ht_ev_clear pc ctx lb lc lh ids writes /\
    ALL (nonoverlapping (word(pc+4904),LENGTH ht_fixed_mc)) writes /\
    ALL (nonoverlapping (word((pc+568)+5422),LENGTH ht_claims_mc)) writes /\
    ALL (nonoverlapping (word((pc+568)+6054),LENGTH ht_target_mc)) writes /\
    ALL (nonoverlapping (word((pc+568)+6439),LENGTH(APPEND ht_ready_mc ht_ten_tail))) writes /\
    ht_i_hold_clear ctx pc base cap writes`;;

let ht_outer_base_keep_spec =
 `!pc stack ctx classes base cap lb lc lh ids ra b x y ns pending ps writes s t.
    ht_outer_base_clear pc stack ctx classes base cap lb lc lh ids writes /\
    ht_protected writes s t /\
    ht_outer_base pc stack ctx classes base cap lb lc lh ids ra b x y ns pending ps s ==>
    ht_outer_base pc stack ctx classes base cap lb lc lh ids ra b x y ns pending ps t`;;

let HT_OUTER_BASE_KEEP = prove
 (ht_outer_base_keep_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_base_clear;ht_outer_base] THEN STRIP_TAC THEN
  let w = `writes:(int64#num)list` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`word_add ctx (word 144):int64`;w;s;`t:x86state`] HT_OUTER_WORD) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_EV_RETAIN THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_I_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded]);;

let ht_outer_slot_clear = new_definition
 `ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes <=>
    ht_outer_base_clear pc stack (FST layout) classes base cap lb lc lh ids writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),32)) writes /\
    ALL (\r. ALL (nonoverlapping r) writes) (ht_proof_regions (FST layout) cells ends room limit) /\
    ALLPAIRS nonoverlapping (ht_projection_regions pool) writes`;;

let ht_outer_extend_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y writes
    u input c xs more tys tms db ns pending prior old tm s t.
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_protected writes s t /\ ht_take_record input = SOME(c,xs,more) /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u input (tys,tms,db,ns,pending) s /\
    ht_projection pool prior old s /\ ht_known prior old layout tys (CONS tm tms) t ==>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y (word_add u (word(2 + LENGTH xs))) more (tys,CONS tm tms,db,ns,pending) t`;;

let HT_OUTER_EXTEND = prove
 (ht_outer_extend_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_slot_clear;HT_OUTER_VIEW] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun tk ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h tk))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_linked] THEN MAP_EVERY EXISTS_TAC [`prior:num->type->bool`;`old:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROJECTION_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_STORE_EXTEND THEN MATCH_MP_TAC HT_STORE_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ps:(num#num)list` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_OUTER_BASE_KEEP;
      FIRST_ASSUM (ASSUME_TAC o SPEC `tm:term` o CONJUNCT2 o MATCH_MP HT_STASH_EXTEND) THEN
      MATCH_MP_TAC HT_STASH_MEMORY] THEN
    MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]]);;
