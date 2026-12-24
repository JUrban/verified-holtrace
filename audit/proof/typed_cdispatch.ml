(* Instantiate the lookup proof using the current operator and
   bijection directories and the payload of this record. *)
needs "../../proof/typed_cstate.ml";;

let HT_TC_PAYLOAD = prove
 (`!a bs pc stack layout ind opbase bijbase size ds p q rs u input c xs more.
    ht_tc_room pc stack layout a bs (ht_td_arrays a bs ind opbase bijbase size) /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    LENGTH xs < 2 EXP 64 - 1 ==>
    ht_tc_room pc stack layout (word_add u (word 1)) xs rs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tc_room;LET_DEF;LET_END_DEF;ALLPAIRS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PAYLOAD THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`];
    MATCH_MP_TAC HT_TD_SPAN_CLEAR THEN MAP_EVERY EXISTS_TAC
     [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;`size:num`;
      `ds:ht_entry list`;`p:int64`;`q:int64`]] THEN ASM_REWRITE_TAC[]);;

let ht_td_croute = new_definition
 `ht_td_croute a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let ctx = FST layout in
    2 * size < 2 EXP 64 /\
    nonoverlapping (word(pc+15185),3928) (word_add ctx (word 400),8) /\
    ht_td_cspace a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors [(word_add ctx (word 400),8)] /\
    ht_td_cspace a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors (ht_tc_scratch callsp) /\
    ALL (nonoverlapping (word_add ctx (word 400),8)) (ht_tc_scratch callsp) /\
    nonoverlapping (word_sub callsp (word 24),24) (classes,512) /\
    ht_tc_room (pc+15185) callsp layout a bs (ht_td_arrays a bs ind opbase bijbase size)`;;

let ht_td_cdispatch_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    val c = 99 /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_croute a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s /\
    (!t. ht_td_cstate job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more (ds,tys,tms,db,labels,req) t /\
       read (memory :> bytes64 (word_add (FST layout) (word 400))) t = word 99 /\
       (ht_oq_selected (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) (word_add u (word 1)) (word(LENGTH xs)) t \/
        read RSP t = word_sub (word_sub stack (word 24)) (word 8) /\ read RIP t = word((pc+15185)+3639) \/
        ht_tc_direct (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (word_add u (word 1)) xs ds tys tms t) ==>
       eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) t) ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_copen_tac =
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_place]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_cstate]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tc_cursor]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]);;

let ht_td_cparts_tac =
  ht_td_copen_tac THEN ht_td_term_link_tac THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k))));;

let ht_td_cgate = ARITH_RULE `(pc+15185)+3578=pc+18763`;;

let HT_TD_CDISPATCH = prove
 (ht_td_cdispatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_croute;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL ht_td_call_args HT_TD_CTAG) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  POP_ASSUM_LIST (fun hs -> MAP_EVERY ASSUME_TAC
     (rev(filter (fun h -> not (vfree_in `s:x86state` (concl h))) hs))) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ht_td_cparts_tac THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ck_tables;ht_b_directory] o GEN_REWRITE_RULE I [ht_aw_live]) THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL ([`pc+15185`;ht_td_call_sp;layout;`word_add u (word 1):int64`;`xs:byte list`;
    `rs:(int64#num)list`] @ ht_td_types_args @ [`ds:ht_entry list`;`tys:type list`;`tms:term list`;
    `q:int64`;`classes:int64`]) HT_TC_ENTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TC_PAYLOAD THEN MAP_EVERY EXISTS_TAC
       [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;`size:num`;
        `ds:ht_entry list`;`p:int64`;`q:int64`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_OI_COUNT] o MATCH_MP HT_TD_RANGES_BOUNDS) THEN
      ASM_ARITH_TAC];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_tc_data] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TC_BYTES THEN ASM_REWRITE_TAC[ht_td_cgate];
      FIRST_ASSUM (MP_TAC o MATCH_MP HT_TG_TAIL) THEN
      REWRITE_TAC[ARITH_RULE `(pc+18763)+350=(pc+15185)+3928`]];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (fun h -> MATCH_MP_TAC(SPEC `t:x86state` h)) THEN
  let w = mk_comb(`ht_tc_scratch`,ht_td_call_sp) in
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THENL
   [MATCH_MP_TAC(SPECL (ht_td_cargs @ [`s:x86state`;`t:x86state`;w]) HT_TD_CSTATE_KEEP);
    MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`]] THEN ASM_REWRITE_TAC[]);;
