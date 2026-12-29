(* The b record extends the type slots. Keep the agreement witnesses
   explicit until the directory and projection have both been reconnected. *)
needs "../../proof/typed_transition.ml";;

let ht_td_link_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req s.
    ht_space layout /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s ==>
    ?p q pin rows rs types old.
       ht_td_manifest root pins ds pin rows /\
       ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
       ht_known types old layout tys tms s /\
       ht_aw_live (FST layout) ds tms types rs p q pin rows 2 size s /\
       (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> types i x))`;;

let ht_td_dir_args = [`p:int64`;`q:int64`;`pin:int64`;mk_var("rows",type_of ht_nm_pins);
    `rs:(int64#num)list`];;

let HT_TD_LINK = prove
 (ht_td_link_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT;HT_OUTER_VIEW;ht_td_extra;ht_td_book] THEN
  STRIP_TAC THEN MP_TAC(SPECL [mk_var("pool",type_of ht_projection_tm);mk_var("layout",type_of ht_layout_tm);
     `ds:ht_entry list`;`tys:type list`;`tms:term list`;`prior:num->type->bool`;`rs:(int64#num)list`;
     `p:int64`;`q:int64`;`pin:int64`;mk_var("rows",type_of ht_nm_pins);`2`;`size:num`;
     `s:x86state`;`old:num->term->bool`] HT_TD_DIRECTORY_LINK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `types:num->type->bool` (X_CHOOSE_THEN `aux:num->term->bool`
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))) THEN
  MAP_EVERY EXISTS_TAC (ht_td_dir_args @ [`types:num->type->bool`;`aux:num->term->bool`]) THEN
  ASM_REWRITE_TAC[]);;

let ht_td_extend = new_definition
 `ht_td_extend tys tms us vs <=>
   (?ty:type. us = CONS ty tys /\ vs:term list = tms) \/
   (?tm. us = tys /\ vs = CONS tm tms)`;;

let HT_TD_EXTEND = prove
 (`!tys tms us vs. ht_td_extend tys tms us vs ==>
    (!i x. ht_slot tms i x ==> ht_slot vs i x) /\
    (!ctx db labels pending ps s. ht_stash ctx (tys,tms,db,labels,pending) ps s ==>
       ht_stash ctx (us,vs,db,labels,pending) ps s) /\
    (!ctx cells ends room limit db s. ht_proof_store ctx cells ends room limit tms db s ==>
       ht_proof_store ctx cells ends room limit vs db s) /\
    (!symbols nc env s. ht_od_table symbols nc env tms s ==> ht_od_table symbols nc env vs s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_extend] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HT_SLOT_EXTEND;HT_STORE_EXTEND;HT_OD_GROW] THEN
  FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_STASH_EXTEND h)) THEN SIMP_TAC[]);;

let HT_TD_EXTEND_RUN = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       writes u input c xs more tys tms db labels pending us vs s t.
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\
    ht_protected writes s t /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u input (tys,tms,db,labels,pending) s /\
    ht_td_extend tys tms us vs /\ ht_linked pool layout us vs t ==>
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws (word_add u (word(2 + LENGTH xs))) more (us,vs,db,labels,pending) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT;ht_outer_slot_clear;HT_OUTER_VIEW] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_EXTEND) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun tk ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h tk))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_STORE_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN ASM_SIMP_TAC[];
    EXISTS_TAC `ps:(num#num)list` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_OUTER_BASE_KEEP;MATCH_MP_TAC HT_STASH_MEMORY];
    MATCH_MP_TAC HT_SG_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_SIMP_TAC[]);;

let ht_td_growth_clear = new_definition
 `ht_td_growth_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes <=>
    ht_td_fixed_clear pc (FST layout) root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 496),16)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ALLPAIRS nonoverlapping (ht_td_arrays a bs ind opbase bijbase size) writes /\
    ALLPAIRS nonoverlapping
      [(word_add (FST layout) (word 376),8);(word_add (FST layout) (word 384),8);
       (word_add (FST layout) (word 480),8);(word_add (FST layout) (word 488),8);
       (word_add (FST layout) (word 456),24)] writes`;;

let ht_td_growth_spec =
 `!a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       ds tys tms db labels req p q pin rows rs types old s t writes us vs ext.
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_td_growth_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ht_td_manifest root pins ds pin rows /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_aw_live (FST layout) ds tms types rs p q pin rows 2 size s /\
    ht_protected writes s t /\ ht_td_extend tys tms us vs /\
    ht_known ext old layout us vs t /\ (!i x. types i x ==> ext i x) ==>
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,us,vs,db,labels,req) t`;;

let HT_TD_GROWTH = prove
 (ht_td_growth_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_extra;ht_td_growth_clear] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_EXTEND) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_book]) THEN
  FIRST_ASSUM (ASSUME_TAC o el 2 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_fixed_clear]) THEN
  ASM_REWRITE_TAC[ht_td_book] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_REQUIRED_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC (ht_td_dir_args @ [`ext:num->type->bool`;`old:num->term->bool`]) THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_TD_DIRECTORY_EXTEND THEN MAP_EVERY EXISTS_TAC [`tms:term list`;`types:num->type->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TD_TABLE_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_td_table_clear] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_SPAN_CLEAR (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_PIN_CLEAR (CONJ h k)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALLPAIRS]) THEN ASM_REWRITE_TAC[APPEND;ALLPAIRS]);;

let HT_TD_STATUS_KEEP = prove
 (`!ctx ds req s t writes.
    ht_tg_status ctx ds req s /\ ht_protected writes s t /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 152),8)) writes ==>
    ht_tg_status ctx ds req t`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [q;`writes:(int64#num)list`;`s:x86state`;`t:x86state`]
    HT_OUTER_WORD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC])
    [`word_add ctx (word 392):int64`;`word_add ctx (word 152):int64`] THEN
  FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_tg_status]) THEN
  ASM_REWRITE_TAC[ht_tg_status;ht_dr_pending]);;

let ht_td_slot_space = new_definition
 `ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes <=>
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\
    ht_td_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 392),8)) writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),8)) writes /\
    ht_td_growth_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let ht_td_slot_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req p q pin rows rs types old s t writes us vs ext.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_tg_status (FST layout) ds req s /\
    ht_td_manifest root pins ds pin rows /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_aw_live (FST layout) ds tms types rs p q pin rows 2 size s /\
    (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> types i x)) /\
    ht_protected writes s t /\ ht_td_extend tys tms us vs /\
    ht_known ext old layout us vs t /\ (!i x. types i x ==> ext i x) /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       (word_add u (word(2 + LENGTH xs))) more (ds,us,vs,db,labels,req) t`;;

let ht_td_extra_args = map (fun i -> el i ht_td_args) ([0;1;2;4] @ (23--33));;
let ht_td_types_args = [`types:num->type->bool`;`old:num->term->bool`];;
let ht_td_change_args = striplist dest_pair ht_td_st @ ht_td_dir_args @ ht_td_types_args @
   [`s:x86state`;`t:x86state`];;

let HT_TD_SLOT = prove
 (ht_td_slot_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_slot_space] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I [ht_outer_slot_clear]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  MP_TAC(SPECL (ht_td_extra_args @ ht_td_change_args @
    [`writes:(int64#num)list`;`us:type list`;`vs:term list`;`ext:num->type->bool`]) HT_TD_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_EXTEND_RUN THEN MAP_EVERY EXISTS_TAC
     [`writes:(int64#num)list`;`input:byte list`;`c:byte`;`tys:type list`;`tms:term list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_RELINK THEN
    MAP_EVERY EXISTS_TAC [`ext:num->type->bool`;`old:num->term->bool`;`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (CHOOSE_THEN STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
    EXISTS_TAC `prev:num->type->bool` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HT_TD_STATUS_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[]]);;
