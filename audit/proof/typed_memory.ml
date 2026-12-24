(* The shared part is exactly the classical store with the external
   goal descriptor. The post-dispatch code can change registers only. *)
needs "../../proof/typed_post.ml";;
needs "../../proof/outer_plain.ml";;

let HT_TD_SPLIT = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws u xs st s.
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u xs st s <=>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y u xs st s /\ ht_sg_goal (FST layout) ptr ws s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_run;ht_ev_save;ht_ev_extra;
    ht_outer_plain;ht_with_exports;ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;
    ht_i_state;ht_ready;ht_exports_of] THEN MESON_TAC[]);;

let HT_TD_RUN_KEEP = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u xs st s t writes.
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\ ht_protected writes s t /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u xs st s ==>
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u xs st t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PROTECT;MATCH_MP_TAC HT_SG_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_TD_SAME_RUN = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws.
    ht_td_same (ht_outer_active a bs (ht_td_run pc stack layout classes cells ends
      room limit pool base cap lb lc lh ids ra b x y ptr ws))`,
  REWRITE_TAC[ht_td_same;ht_outer_active;HT_TD_SPLIT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_MEMORY;MATCH_MP_TAC HT_TD_GOAL_MEMORY] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_TD_SAME = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws extra.
    ht_td_same (ht_td_state job pc stack (FST layout)
      (ht_outer_active a bs (ht_td_run pc stack layout classes cells ends
      room limit pool base cap lb lc lh ids ra b x y ptr ws)) extra)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HT_TD_SAME_STATE THEN REWRITE_TAC[HT_TD_SAME_RUN]);;
