(* The exact jump at driver offset 54 and both outcomes of the
   extension guard. Failure is safe even if the stores have changed. *)
needs "../../proof/outer_growth.ml";;

let HT_OUTER_JUMP_FRAME = prove
 (`!s t. (MAYCHANGE [RIP] ,, MAYCHANGE [events]) s t ==>
    ht_og_saved s t /\ read RAX t = read RAX s`,
  REWRITE_TAC[ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_outer_post_spec =
 `!a bs pc stack ctx k st z. k < 256 ==>
   ensures x86
     (\s. bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          ht_drive_resume a bs pc stack ctx z s /\
          (~(z = word 0) ==> ht_og_need k ctx st s /\
            read (memory :> bytes64 (word_add ctx (word 400))) s = word k))
     (\s. ht_drive_out pc stack (word 0) s \/
          ht_outer_resume a bs pc stack ctx s /\ ~(z = word 0) /\ ht_overlay_filter k st)
     (\s t. read memory t = read memory s)`;;

let HT_OUTER_POST = prove
 (ht_outer_post_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_drive_resume] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC (SPEC `pc:num` HT_OUTER_JUMP) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_JUMP_FRAME)) THEN
  MP_TAC(SPECL [`pc+15185`;`ctx:int64`;`k:num`;
      `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `z:int64`] HT_OG_POST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC (REWRITE_RULE[ht_og_saved;ht_claim_regs]
       (check (fun th -> fst(strip_comb(concl th)) = `ht_og_saved`) h))) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(pc+15185)+5=pc+15190`;bytes_loaded;READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM bytes_loaded] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc+15185`;`ctx:int64`;`k:num`;
       `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
       `s:x86state`;`u:x86state`] HT_OG_NEED_KEEP) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_og_post_out;HT_OG_OFFSET] THEN STRIP_TAC THEN
  ht_og_now THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_og_saved;ht_claim_regs;
    bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_drive_out;ht_outer_resume;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]);;

let ht_outer_after = new_definition
 `ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs line st s <=>
    (ht_drive_out pc (word_sub stack (word 24)) (word 0) s /\ ht_drive_saved stack ra b x y s) \/
    (ht_outer_resume u xs pc (word_sub stack (word 24)) (FST layout) s /\
      ?st'. ht_ax_step (ht_xa_allow axs) line st = SOME st' /\
        ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs st' s)`;;

let HT_OUTER_REJECT = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs line st s.
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) (word 0) s /\
    ht_drive_saved stack ra b x y s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs line st) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let body = `word_sub stack (word 24):int64` in
  MP_TAC(SPECL [`u:int64`;`xs:byte list`;`pc:num`;body;ht_t_ctx;`0`;`ht_initial`;`word 0:int64`]
      HT_OUTER_POST) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_outer_after;ht_drive_saved;READ_COMPONENT_COMPOSE]);;

let ht_outer_accept_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs line st
    env rest fresh tys tms db ns pending k z s.
    k < 256 /\ ht_fp_progress whole env rest /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) z s /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs (tys,tms,db,ns,pending) s /\
    ht_outer_extra pc (FST layout) root pins ptr ws axs symbols nc env rest fresh tms (SOME k) s /\
    ht_og_need k (FST layout) (tys,tms,db,ns,pending) s /\
    (ht_overlay_filter k (tys,tms,db,ns,pending) ==> ht_ax_step (ht_xa_allow axs) line st = SOME (env,fresh,tys,tms,db,ns,pending)) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs line st) s`;;

let HT_OUTER_EXTRA_MEMORY = prove
 (`!pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag s t.
    read memory t = read memory s /\
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag s ==>
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms NONE t`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`root:int64`;el 22 ht_outer_params;
     `ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;`symbols:int64`;`nc:num`] HT_OUTER_EXTRA_SAFE) THEN
  DISCH_THEN (MP_TAC o SPECL (ht_outer_fields @ [`NONE:num option`;`[]:(int64#num)list`])) THEN
  REWRITE_TAC[ht_outer_clear;ht_outer_fixed_clear;ht_xa_safe;ht_sg_clear;ht_pins_clear;ALL;ALLPAIRS;
     GSYM ALLPAIRS_MEM;MEM;ht_ev_safe] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:x86state`;`t:x86state`]) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE;ht_outer_extra;ht_outer_tag] THEN MESON_TAC[]);;

let HT_OUTER_ACCEPT = prove
 (ht_outer_accept_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_extra;ht_outer_fixed;ht_outer_tag]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_extra`) h))) THEN
  MP_TAC(SPECL [`u:int64`;`xs:byte list`;`pc:num`;`word_sub stack (word 24):int64`;ht_t_ctx;
      `k:num`;ht_outer_st;`z:int64`] HT_OUTER_POST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_og_now THEN REWRITE_TAC[ht_outer_after] THENL
   [DISJ1_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_drive_saved;READ_COMPONENT_COMPOSE];DISJ2_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC (mk_pair(`env:(string#term)list`,mk_pair(`fresh:bool`,ht_outer_st))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[];REWRITE_TAC[ht_outer_state]] THEN
  EXISTS_TAC `rest:(string#term option)list` THEN ASM_REWRITE_TAC[HT_OUTER_SPLIT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_MEMORY THEN EXISTS_TAC `s:x86state`;
    MATCH_MP_TAC HT_OUTER_EXTRA_MEMORY THEN MAP_EVERY EXISTS_TAC [`SOME k:num option`;`s:x86state`]] THEN
  ASM_REWRITE_TAC[]);;
