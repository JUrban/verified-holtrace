(* The b payload uses 144 bytes for sixteen arguments and two counters.
   Its callee sees the original type slots and the operator directory. *)
needs "../../proof/typed_enter.ml";;
needs "../../proof/type_store.ml";;

let ht_tg_b_room = new_definition
 `ht_tg_b_room pc stack layout a bs tbl rs <=>
    ht_tg_start_room F pc stack (FST layout) a bs tbl /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_tg_open_writes F stack (FST layout)) /\
    ALLPAIRS nonoverlapping (CONS (word_add (FST layout) (word 456),24) rs)
      (ht_tg_open_writes F stack (FST layout)) /\
    ht_tg_restore_site pc stack (FST layout)
      (ht_b_writes layout (ht_tg_sp F stack) (ht_tg_buf F stack) 16) /\
    ht_b_layout layout a bs tbl (ht_tg_buf F stack) 16 (pc+746) (ht_tg_sp F stack) rs`;;

let ht_tg_graph = new_definition
 `ht_tg_graph layout prior old us vs ds rs p i s <=>
    ht_known prior old layout us vs s /\
    ht_b_directory (FST layout) ds prior rs p i s`;;

let HT_TG_B_GRAPH = prove
 (`!layout prior old us vs ds rs p i s t.
    read memory t = read memory s /\ ht_tg_graph layout prior old us vs ds rs p i s ==>
    ht_tg_graph layout prior old us vs ds rs p i t`,
  REWRITE_TAC[ht_tg_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC HT_BS_STATIC THENL
   [EXISTS_TAC (mk_comb(`ht_regions`,ht_chn_layout));
    EXISTS_TAC (vsubst [ht_at_ctx,`ctx:int64`] `CONS (word_add (ctx:int64) (word 456),24) rs`)] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT;HT_B_DIRECTORY_FOOTPRINT]);;

let HT_TG_B_LENGTH = prove
 (`LENGTH ht_bfull_mc = 1843`,
  REWRITE_TAC[ht_bfull_mc;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TG_B_STAGE = prove
 (`!pc stack layout prior old us vs ds a bs tbl ra rs p i x y s t.
    ht_tg_b_room pc stack layout a bs tbl rs /\
    bytes_loaded s (word pc) ht_typedgate_mc /\ ht_tg_graph layout prior old us vs ds rs p i s /\
    ht_tg_open_frame F stack (FST layout) s t /\
    ht_tg_called F pc stack (FST layout) a bs tbl ra (word 98) x y t ==>
    ht_b_ready layout prior old us vs ds a bs tbl (ht_tg_buf F stack) 16
      (pc+746) (ht_tg_sp F stack) (word(pc+140)) rs p i t`,
  REWRITE_TAC[ht_tg_b_room;ht_tg_graph;ht_tg_called;ht_tg_decode;ht_b_ready] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_START_ROOM) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_OPEN_KEEP) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_B) THEN
  let ws = vsubst [ht_at_ctx,`ctx:int64`] `ht_tg_open_writes F stack ctx` in
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN ASM_REWRITE_TAC[HT_TG_B_LENGTH];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [mk_comb(`ht_regions`,ht_chn_layout);ws;`s:x86state`] THEN ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [vsubst [ht_at_ctx,`ctx:int64`] `CONS (word_add (ctx:int64) (word 456),24) rs`;ws;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT]]);;

let ht_tg_b_result = new_definition
 `ht_tg_b_result layout prior old us vs ds bs rs p i policy db names req s <=>
    read RAX s = word 0 \/ ?ty.
      ht_full_record policy (CONS 98 (MAP val (bs:byte list))) (ds,us,vs,db,names,req) =
        SOME(ds,CONS ty us,vs,db,names,req) /\
      ht_type_slots ds (CONS ty us) /\
      ht_marker_hidden (FST layout) (LENGTH(CONS ty us)) i s /\
      ht_tg_graph layout (ht_add_graph prior (val(read RAX s)) ty) old (CONS ty us) vs ds rs p i s`;;

let HT_TG_B_AFTER = prove
 (`!layout prior old us vs ds bs rs p i policy db names req s t.
    ht_tg_close_frame s t /\ ht_tg_b_result layout prior old us vs ds bs rs p i policy db names req s ==>
    ht_tg_b_result layout prior old us vs ds bs rs p i policy db names req t`,
  REWRITE_TAC[ht_tg_b_result] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_CLOSE_KEEP) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_marker_hidden;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_marker_hidden;READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_TG_B_GRAPH THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_tg_b_pre = new_definition
 `ht_tg_b_pre pc stack ra layout prior old us vs ds a bs tbl rs p i s <=>
    bytes_loaded s (word pc) ht_typedgate_mc /\ ht_tg_graph layout prior old us vs ds rs p i s /\
    read RDX s = word 98 /\ ht_tg_decode stack ra (FST layout) tbl a bs s`;;

let HT_TG_B_PRE = prove
 (`!pc stack ra layout prior old us vs ds a bs tbl rs p i s t.
    ht_tg_step s t /\ ht_tg_b_pre pc stack ra layout prior old us vs ds a bs tbl rs p i s ==>
    ht_tg_b_pre pc stack ra layout prior old us vs ds a bs tbl rs p i t`,
  REWRITE_TAC[ht_tg_b_pre] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_TG_B_GRAPH;MATCH_MP_TAC HT_TG_DECODE_STEP] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;
