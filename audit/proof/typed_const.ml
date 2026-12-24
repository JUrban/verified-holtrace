(* The c record from driver landing to the post-record guard. *)
needs "../../proof/typed_ccommit.ml";;

let ht_td_cfail_tac typed =
  (if typed then
     FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TG_CODE) THEN
     HT_CHAIN_TAC(SPECL [`pc+18763`;ht_td_call_sp;`word(pc+54):int64`] HT_TG_RETURN)
   else HT_CHAIN_TAC(SPECL [`pc+15185`;ht_td_call_sp;`word(pc+54):int64`] HT_OD_BAD)) THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+18763)+61=(pc+15185)+3639`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TD_REJECT THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME)) THEN
  REWRITE_TAC[ht_td_failed;GSYM (ASSUME `ht_drive_mc = ht_typeddrive_mc`)] THEN
  UNDISCH_THEN `ht_drive_mc = ht_typeddrive_mc` (fun _ -> ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[bytes_loaded;ht_drive_saved;READ_COMPONENT_COMPOSE];;

let ht_td_const_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_const_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 99 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_CONST_CASE = prove
 (ht_td_const_case_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_const_space]) THEN
  MATCH_MP_TAC(SPECL ht_td_call_args HT_TD_CDISPATCH) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  POP_ASSUM_LIST (fun hs -> MAP_EVERY ASSUME_TAC
     (rev(filter (fun h -> not (vfree_in `s:x86state` (concl h))) hs))) THEN
  X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_oq_selected] THEN STRIP_TAC THENL
   [ht_td_copen_tac THEN ht_td_cfail_tac false;
    ht_td_copen_tac THEN MATCH_MP_TAC(SPECL ht_td_decl_body_args HT_TD_DECL_BODY) THEN
    ASM_REWRITE_TAC[ht_td_decl;ht_late_decl_route;ht_late_decl_call;FST;SND;ARITH;GSYM HT_OUTER_C_OFFSET];
    ALL_TAC;
    ht_td_copen_tac THEN ht_td_cfail_tac true;ALL_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_cargs @ [`s:x86state`]) HT_TD_CREAD) THEN ASM_REWRITE_TAC[]);;
