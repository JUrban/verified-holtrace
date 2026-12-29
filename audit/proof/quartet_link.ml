(* The shared operand decoder reserves this subrange in both copies.
   The reader call targets the first one, at 229+783 in the driver. *)
let HT_QUARTET_CODE = BYTES_LOADED_SUBPROGRAM_RULE ht_dispatch_mc ht_quartet_mc 783;;

let HT_QUARTET_LIVE = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
     ra b x y ptr ws a bs u input tys tms db labels req s.
    ht_td_space stack (FST layout) pc ==>
    (ht_outer_active a bs (ht_td_run pc stack layout classes cells ends room limit pool
        base cap lb lc lh ids ra b x y ptr ws) u input (tys,tms,db,labels,req) s ==>
     ht_quartet_at pc (word_sub stack (word 24)) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_active;ht_td_space;ht_td_run;ht_with_exports;
    ht_ev_run;LET_DEF;LET_END_DEF;ht_ev_restrict;ht_i_state;ht_ready;ht_static;ht_quartet_at] THEN
  STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP HT_QUARTET_CODE) THEN REWRITE_TAC[GSYM ADD_ASSOC;ARITH];
    NONOVERLAPPING_TAC]);;
