(* The ordinary checker and the typed checker share the return site
   and its guards on f, F and S. *)
needs "../../proof/outer_start.ml";;
needs "../outer-proof/opaque_post_state.ml";;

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
