(* The tag word is outside the graph, companion table, request and
   theorem archive. It can therefore be set before the t handler. *)
needs "../../proof/typed_d.ml";;

let ht_tg_tag = new_definition
 `ht_tg_tag ctx = [(word_add ctx (word 400):int64,8)]`;;

let ht_tg_t_clear = new_definition
 `ht_tg_t_clear layout rs cells ends room limit <=>
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_tg_tag (FST layout)) /\
    ALLPAIRS nonoverlapping rs (ht_tg_tag (FST layout)) /\
    ALLPAIRS nonoverlapping [(cells,8*room);(ends,8*(limit+1))] (ht_tg_tag (FST layout))`;;

let HT_TG_PENDING = prove
 (`!ctx ds req s t.
    ht_protected (ht_tg_tag ctx) s t /\ ht_dr_pending ctx ds req s ==>
    ht_dr_pending ctx ds req t`,
  REWRITE_TAC[ht_dr_pending] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`d:ht_entry`;`rep:bool`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [`ht_tg_tag ctx`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_tg_tag;ALL] THEN NONOVERLAPPING_TAC);;

let HT_TG_T_KEEP = prove
 (`!layout rs q prior old us vs req ds cells ends used room limit db s t.
    ht_tg_t_clear layout rs cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db s /\
    ht_protected (ht_tg_tag (FST layout)) s t ==>
    ht_bp_state layout rs q prior old us vs req ds cells ends used room limit db t`,
  REWRITE_TAC[ht_bp_state;ht_tg_t_clear;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ws = mk_comb(`ht_tg_tag`,ht_at_ctx) in
  let frame rs th = MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC [rs;ws;`s:x86state`] THEN
      ASM_REWRITE_TAC[th;ALLPAIRS] in
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TG_PENDING THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    frame (mk_comb(`ht_regions`,ht_chn_layout)) HT_KNOWN_FOOTPRINT;
    frame `rs:(int64#num)list` HT_BIJ_FOOTPRINT;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    frame `[(cells:int64,8*used);(ends:int64,8*SUC(LENGTH(db:(term list#term)list)))]`
      HT_ARCHIVE_FOOTPRINT THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_tg_tag;ALL]) THEN
      REWRITE_TAC[ht_tg_tag;ALL] THEN CONJ_TAC THEN NONOVERLAPPING_TAC] THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_tg_tag;ALL] THEN NONOVERLAPPING_TAC);;

let HT_TG_AFTER_LOG = prove
 (`!ctx s t u. ht_tg_step s t /\ ht_tg_log ctx t u ==>
    ht_claim_regs s u /\ ht_protected (ht_tg_tag ctx) s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TG_LOG_KEEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE;ASSUME `read memory t = read memory s`]) THEN
  ASM_REWRITE_TAC[ht_tg_tag;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE]);;

let ht_tg_t_effect = new_definition
 `ht_tg_t_effect stack ctx cells ends room limit s t <=>
    ht_claim_regs s t /\
    ht_protected [(word_add ctx (word 400),8);(word_sub stack (word 56),56);
                  (word_add ctx (word 176),8);(word_add ctx (word 392),8);
                  (cells,8*room);(ends,8*(limit+1))] s t`;;

let HT_TG_T_EFFECT = prove
 (`!stack ctx cells ends room limit s u v.
    ht_claim_regs s u /\ ht_protected (ht_tg_tag ctx) s u /\
    ht_bp_effect stack ctx cells ends room limit u v ==>
    ht_tg_t_effect stack ctx cells ends room limit s v`,
  REWRITE_TAC[ht_tg_tag;ht_bp_effect;ht_claim_regs;ht_protected;ALL;ht_tg_t_effect] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n)) u` THEN ASM_SIMP_TAC[]);;

let HT_TG_T_TAG = prove
 (`!layout rs stack ctx cells ends room limit t u.
    ht_tg_t_clear layout rs cells ends room limit /\ FST layout = ctx /\
    nonoverlapping (ctx,512) (word_sub stack (word 56),56) /\
    ht_bp_effect stack ctx cells ends room limit t u /\
    read (memory :> bytes64 (word_add ctx (word 400))) t = word 116 ==>
    read (memory :> bytes64 (word_add ctx (word 400))) u = word 116`,
  REWRITE_TAC[ht_bp_effect;ht_tg_t_clear;ht_tg_tag;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[check (fun th -> is_eq (concl th) && lhand(concl th) = ht_at_ctx) h])) THEN
  MATCH_MP_TAC HT_WORD_FRAME THEN
  MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 56):int64,56);
     (word_add ctx (word 176),8);(word_add ctx (word 392),8);
     (cells,8*room);(ends,8*(limit+1))]`;`t:x86state`] THEN
  ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_TG_T_START = prove
 (`!ctx ds req s. 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\ ht_dr_pending ctx ds req s ==>
    ht_tg_route (word 116) (read (memory :> bytes64 (word_add ctx (word 392))) s)
                           (read (memory :> bytes64 (word_add ctx (word 152))) s) = 96`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TG_THRESHOLD) THEN
  REWRITE_TAC[ht_tg_route;GSYM NOT_LT] THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let ht_tg_t_site = new_definition
 `ht_tg_t_site pc stack layout rs cells ends room limit a bs tbl <=>
   ht_tg_t_clear layout rs cells ends room limit /\
   ht_bp_site ((pc+5827)+337) stack layout rs cells ends room limit /\
   ALL (\r. nonoverlapping r (word_add (FST layout) (word 400),8))
      [(stack,8);(a,LENGTH(bs:byte list));(tbl,512);(word pc,6957)] /\
   ALL (nonoverlapping (word_sub stack (word 56),56))
      [(word pc,6957);(a,LENGTH bs);(tbl,512);(FST layout,512);(stack,8)]`;;

let HT_TG_T_SPACE = prove
 (`!pc stack layout rs cells ends room limit a bs tbl.
    ht_tg_t_site pc stack layout rs cells ends room limit a bs tbl ==>
    ht_tg_t_clear layout rs cells ends room limit /\
    ht_bp_site ((pc+5827)+337) stack layout rs cells ends room limit /\
    nonoverlapping (word pc,350) (word_add (FST layout) (word 400),8) /\
    ALL (\r. nonoverlapping r (word_add (FST layout) (word 400),8)) [(stack,8);(a,LENGTH bs);(tbl,512)] /\
    nonoverlapping (word(pc+5827),1130) (word_add (FST layout) (word 400),8) /\
    nonoverlapping (FST layout,512) (word_sub stack (word 56),56) /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
      [(word(pc+5827),337);(a,LENGTH bs);(tbl,512);(stack,8)]`,
  REWRITE_TAC[ht_tg_t_site;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC (mk_eq(`ctx:int64`,ht_at_ctx)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_TG_T_LENGTH = prove
 (`LENGTH ht_bijtheorem_mc = 1130`,
  REWRITE_TAC[ht_bijtheorem_mc;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TG_T_STAGE = prove
 (`!pc stack ra layout rs cells ends room limit tbl a bs s t u n.
    ht_tg_t_site pc stack layout rs cells ends room limit a bs tbl /\
    bytes_loaded s (word pc) ht_typedgate_mc /\
    ht_tg_decode stack ra (FST layout) tbl a bs s /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = n /\
    ht_tg_step s t /\ ht_tg_log (FST layout) t u ==>
    bytes_loaded u (word(pc+5827)) ht_bijtheorem_mc /\
    ht_tg_decode stack ra (FST layout) tbl a bs u /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) u = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_T_SPACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved] o MATCH_MP HT_TG_STEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_LOG_KEEP) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_T) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TG_CODE_LOG THEN MAP_EVERY EXISTS_TAC [ht_at_ctx;`t:x86state`] THEN
    ASM_REWRITE_TAC[HT_TG_T_LENGTH] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_TG_DECODE_LOG THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_TG_DECODE_STEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (vsubst [ht_at_ctx,`ctx:int64`]
      `read (memory :> bytes64 (word_add ctx (word 128))) t`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TG_WORD_SAVED THEN EXISTS_TAC (vsubst [ht_at_ctx,`ctx:int64`]
        `word_add ctx (word 400):int64`) THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]]]);;
