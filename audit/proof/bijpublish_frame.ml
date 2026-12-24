(* The stack is the only mutable region until the selector returns.
   In particular the proof archive survives even on a failed check. *)
needs "../../proof/bijpublish_code.ml";;
needs "../outer-proof/live_regions.ml";;
needs "../../proof/write_regions.ml";;

let ht_bp_state = new_definition
 `ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s <=>
    ht_dr_pending (FST layout) ds req s /\
    read (memory :> bytes64 (word_add (FST layout) (word 480))) s = q /\
    ht_known prior old layout us vs s /\ ht_bij_store rs prior vs q (FILTER ht_subset_entry ds) s /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(LENGTH db) /\
    read (memory :> bytes64 (word_add (FST layout) (word 184))) s = cells /\
    read (memory :> bytes64 (word_add (FST layout) (word 192))) s = word room /\
    read (memory :> bytes64 (word_add (FST layout) (word 200))) s = ends /\
    read (memory :> bytes64 (word_add (FST layout) (word 208))) s = word limit /\
    ht_archive cells ends used vs db s`;;

let ht_bp_ws = new_definition
 `ht_bp_ws stack = [(word_sub stack (word 56):int64,56)]`;;

let ht_bp_clear = new_definition
 `ht_bp_clear stack layout rs cells ends room limit <=>
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_bp_ws stack) /\
    ALLPAIRS nonoverlapping rs (ht_bp_ws stack) /\
    ALLPAIRS nonoverlapping [(FST layout,496);(cells,8*room);(ends,8*(limit+1))] (ht_bp_ws stack)`;;

let HT_BP_PENDING = prove
 (`!ctx ds req s t stack.
    nonoverlapping (ctx,496) (word_sub stack (word 56),56) /\
    ht_protected (ht_bp_ws stack) s t /\ ht_dr_pending ctx ds req s ==>
    ht_dr_pending ctx ds req t`,
  REWRITE_TAC[ht_dr_pending] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`d:ht_entry`;`rep:bool`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [`ht_bp_ws stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_bp_ws;ALL] THEN NONOVERLAPPING_TAC);;

let HT_BP_KEEP = prove
 (`!layout rs q prior old us vs req ds cells ends used room limit db s t stack.
    ht_bp_clear stack layout rs cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s /\
    ht_protected (ht_bp_ws stack) s t ==>
    ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db t`,
  REWRITE_TAC[ht_bp_state;ht_bp_clear;ALLPAIRS;ht_bp_ws;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ws = `[(word_sub stack (word 56):int64,56)]` in
  let frame rs th = MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC [rs;ws;`s:x86state`] THEN
      ASM_REWRITE_TAC[th;ALLPAIRS;ALL] in
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BP_PENDING THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`stack:int64`] THEN
    ASM_REWRITE_TAC[ht_bp_ws];
    ALL_TAC;
    frame (mk_comb(`ht_regions`,ht_chn_layout)) HT_KNOWN_FOOTPRINT;
    frame `rs:(int64#num)list` HT_BIJ_FOOTPRINT;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    frame `[(cells:int64,8*used);(ends:int64,8*SUC(LENGTH(db:(term list#term)list)))]`
      HT_ARCHIVE_FOOTPRINT THEN CONJ_TAC THEN NONOVERLAPPING_TAC] THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `496` THEN
  ASM_REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_BP_LEN = prove
 (`LENGTH ht_bijpublish_mc = 793`,
  REWRITE_TAC[ht_bijpublish_mc;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_bp_live = new_definition
 `ht_bp_live pc stack ra layout rs q prior old us vs req ds cells ends used room limit db s <=>
    bytes_loaded s (word pc) ht_bijpublish_mc /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = FST layout /\
    ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s`;;

let ht_bp_site = new_definition
 `ht_bp_site pc stack layout rs cells ends room limit <=>
    ht_space layout /\ ht_bp_clear stack layout rs cells ends room limit /\
    ALLPAIRS nonoverlapping [(word pc,793);(stack,8)] (ht_bp_ws stack) /\
    ht_fact_layout (pc+14) stack (FST layout) cells ends room limit`;;

let HT_BP_LIVE = prove
 (`!pc stack ra layout rs q prior old us vs req ds cells ends used room limit db s t.
    ht_bp_site pc stack layout rs cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_bp_live pc stack ra layout rs q prior old us vs req ds cells ends used room limit db s /\
    ht_claim_regs s t /\ ht_protected (ht_bp_ws stack) s t ==>
    ht_bp_live pc stack ra layout rs q prior old us vs req ds cells ends used room limit db t`,
  REWRITE_TAC[ht_bp_site;ht_bp_live;ht_claim_regs;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_BP_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`stack:int64`] THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`ht_bp_ws stack`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_BP_LEN]);;

let HT_BP_SMALL = prove
 (`!stack. ht_subwrites [(word_sub (word_sub stack (word 16)) (word 40),40)] (ht_bp_ws stack)`,
  REWRITE_TAC[ht_subwrites;FORALL_PAIR_THM;ht_bp_ws;ALL] THEN REPEAT STRIP_TAC THEN
  NONOVERLAPPING_TAC);;

let HT_BP_SPACE = prove
 (`!pc stack layout rs cells ends room limit.
    ht_bp_site pc stack layout rs cells ends room limit ==>
    nonoverlapping (word pc,14) (word_sub stack (word 56),56) /\
    ht_bj_space ((pc+99)+43) (word_sub stack (word 16)) layout rs`,
  REWRITE_TAC[ht_bp_site;ht_bp_clear;ht_bj_space;ALLPAIRS;ht_bp_ws;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  (NONOVERLAPPING_TAC ORELSE
    (MATCH_MP_TAC HT_SUBWRITES_PAIRS THEN EXISTS_TAC `ht_bp_ws stack` THEN
     ASM_REWRITE_TAC[HT_BP_SMALL;ht_bp_ws])));;

let HT_BP_SAVED = prove
 (`!stack t u i.
    read (memory :> bytes64 (word_sub stack (word 8))) t = word i /\
    ht_bc_frame (word_sub stack (word 16)) t u ==>
    read (memory :> bytes64 (word_sub stack (word 8))) u = word i /\
    ht_claim_regs t u /\ ht_protected (ht_bp_ws stack) t u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_bc_frame] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_SUBWRITES_FRAME] THEN
  EXISTS_TAC `[(word_sub (word_sub stack (word 16)) (word 40):int64,40)]` THENL
   [EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC;
    ASM_REWRITE_TAC[HT_BP_SMALL]]);;

let ht_bp_effect = new_definition
 `ht_bp_effect stack ctx cells ends room limit s t <=>
    ht_claim_regs s t /\
    ht_protected [(word_sub stack (word 56),56);
                  (word_add ctx (word 176),8);(word_add ctx (word 392),8);
                  (cells,8*room);(ends,8*(limit+1))] s t`;;

let HT_BP_JOIN = prove
 (`!stack s t u v.
    ht_claim_regs s t /\ ht_protected (ht_bp_ws stack) s t /\
    ht_claim_regs t u /\ ht_protected (ht_bp_ws stack) t u /\ ht_dh_post u v ==>
    ht_claim_regs s v /\ ht_protected (ht_bp_ws stack) s v`,
  REWRITE_TAC[ht_claim_regs;ht_protected;ht_dh_post;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_BP_EFFECT = prove
 (`!stack ctx cells ends room limit s v w.
    ht_claim_regs s v /\ ht_protected (ht_bp_ws stack) s v /\
    ht_ob_effect ctx cells ends room limit v w ==>
    ht_bp_effect stack ctx cells ends room limit s w`,
  REWRITE_TAC[ht_ob_effect;ht_bp_effect;ht_bp_ws;ht_claim_regs;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_BP_FAIL = prove
 (`!stack ctx cells ends room limit s v.
    ht_claim_regs s v /\ ht_protected (ht_bp_ws stack) s v ==>
    ht_bp_effect stack ctx cells ends room limit s v`,
  REWRITE_TAC[ht_bp_effect;ht_bp_ws;ht_protected;ALL] THEN MESON_TAC[]);;
