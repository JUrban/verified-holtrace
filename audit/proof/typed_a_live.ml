(* The outer A wrapper has one descriptor array for 16 fields, followed
   by 16 type IDs. The inner return address is immediately below them. *)
needs "../../proof/typed_b.ml";;

let ht_tg_arr = new_definition
 `ht_tg_arr stack = word_sub stack (word 144):int64`;;

let ht_tg_a_writes = new_definition
 `ht_tg_a_writes layout stack p q =
    ht_al_writes layout (ht_tg_sp T stack) (ht_tg_buf T stack) (ht_tg_arr stack) 16 p q`;;

let ht_tg_a_clear = new_definition
 `ht_tg_a_clear pc stack ctx layout a bs tbl cells ends room limit rs pin pins p q <=>
    ht_tg_start_room T pc stack ctx a bs tbl /\
    ht_tg_restore_site pc stack ctx (ht_tg_a_writes layout stack p q) /\
    ht_al_clear (pc+2589) stack ctx rs pin pins (ht_tg_open_writes T stack ctx) /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_tg_open_writes T stack ctx) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
      (ht_tg_open_writes T stack ctx)`;;

let HT_TG_A_STATIC = prove
 (`!ctx ds tms prior rs p q pin pins mark cap s t.
    read memory t = read memory s /\ ht_aw_live ctx ds tms prior rs p q pin pins mark cap s ==>
    ht_aw_live ctx ds tms prior rs p q pin pins mark cap t`,
  REWRITE_TAC[ht_aw_live;ht_ck_tables] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_PINS_KEEP THEN
    MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ht_pins_clear;ALL;GSYM ALLPAIRS_MEM;MEM;ht_protected;READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_BS_STATIC THEN
    MAP_EVERY EXISTS_TAC [`CONS (word_add (ctx:int64) (word 456),24) rs`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT];
    ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_BS_STATIC THEN MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_BIJ_FOOTPRINT]] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let HT_TG_A_DONE = prove
 (`!ctx layout ds d tys tms prior old rs p q pin rest mark cap a len s t.
    ht_tg_close_frame s t /\ ht_al_done ctx layout ds d tys tms prior old rs p q pin rest mark cap a len s ==>
    ht_al_done ctx layout ds d tys tms prior old rs p q pin rest mark cap a len t`,
  REWRITE_TAC[ht_al_done] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_CLOSE_KEEP) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    MAP_EVERY EXISTS_TAC [`more:(int64#num)list`;`types:num->type->bool`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_TG_A_STATIC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_BS_STATIC THEN MAP_EVERY EXISTS_TAC
       [mk_comb(`ht_regions`,ht_chn_layout);`s:x86state`] THEN ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT]]]);;

let HT_TG_A_AFTER = prove
 (`!ctx layout policy ds tys tms db labels req prior old rs p q pin pins mark cap a bs s t.
    ht_tg_close_frame s t /\
    ht_al_success ctx layout policy ds tys tms db labels req prior old rs p q pin pins mark cap a bs s ==>
    ht_al_success ctx layout policy ds tys tms db labels req prior old rs p q pin pins mark cap a bs t`,
  REWRITE_TAC[ht_al_success;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`name:string`;`absn:string`;`repn:string`;`vs:string list`;`pred:term`;
    `f:(int64#byte list)#(int64#int16 list)#int64#int16 list`;
    `g:(int64#byte list)#(int64#int16 list)#int64#int16 list`;
    `rest:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TG_A_DONE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_tg_a_pre = new_definition
 `ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
      prior old rs p q pin pins mark cap s <=>
    bytes_loaded s (word pc) ht_typedgate_mc /\ ht_tg_decode stack ra ctx tbl a bs s /\
    read RDX s = word 65 /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH tys) /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s /\
    ht_aw_live ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64)) pin pins mark cap s`;;

let HT_TG_A_PRE = prove
 (`!pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
      prior old rs p q pin pins mark cap s t.
    ht_tg_step s t /\
    ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
       prior old rs p q pin pins mark cap s ==>
    ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
       prior old rs p q pin pins mark cap t`,
  REWRITE_TAC[ht_tg_a_pre] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TG_DECODE_STEP;
    MATCH_MP_TAC HT_BS_STATIC THEN EXISTS_TAC (mk_comb(`ht_regions`,ht_chn_layout));
    MATCH_MP_TAC HT_BS_STATIC THEN EXISTS_TAC (vsubst [ht_at_ctx,`ctx:int64`]
       `ht_proof_regions ctx cells ends room limit`);
    MATCH_MP_TAC HT_TG_A_STATIC] THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT;HT_STORE_FOOTPRINT]);;

let HT_TG_A_STAGE = prove
 (`!pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
      prior old rs p q pin pins mark cap x y s t.
    ht_tg_a_clear pc stack ctx layout a bs tbl cells ends room limit rs pin pins p q /\
    ht_tg_a_pre pc stack ra a bs tbl ctx layout cells ends room limit ds tys tms db
       prior old rs p q pin pins mark cap s /\
    ht_tg_open_frame T stack ctx s t /\
    ht_tg_called T pc stack ctx a bs tbl ra (word 65) x y t ==>
    ht_al_entry (pc+2589) (ht_tg_sp T stack) (word(pc+201)) (ht_tg_arr stack) a bs tbl ctx
       (ht_tg_buf T stack) 16 (LENGTH tys) (LENGTH tms) (LENGTH db) t /\
    ht_known prior old layout tys tms t /\
    ht_proof_store (FST layout) cells ends room limit tms db t /\
    ht_aw_live ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64)) pin pins mark cap t`,
  REWRITE_TAC[ht_tg_a_clear;ht_tg_a_pre;ht_tg_called;ht_tg_decode;ht_al_entry;ht_tg_arr] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_A) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_OPEN_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_START_ROOM) THEN
  let ws = `ht_tg_open_writes T stack ctx` in
  MP_TAC(INST [`pc+2589`,`pc:num`;`word_add p (word 32):int64`,`p:int64`;
    `word_add q (word 64):int64`,`q:int64`;ws,`ws:(int64#num)list`] (SPEC_ALL HT_AL_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_al_live;ht_al_frame];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_al_live])] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [mk_comb(`ht_regions`,ht_chn_layout);ws;`s:x86state`] THEN ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [vsubst [ht_at_ctx,`ctx:int64`] `ht_proof_regions ctx cells ends room limit`;ws;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_STORE_FOOTPRINT]] THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TG_HEADER THEN ASM_REWRITE_TAC[ARITH]);;
