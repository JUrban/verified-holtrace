(* The outer EOF call either returns zero immediately or enters the
   ordinary goal checker with all declarations consumed. *)
needs "../../proof/outer_boot.ml";;
needs "../../proof/outer_eof.ml";;
needs "../../proof/outer_verify.ml";;

let ht_og_finish_spec =
 `!pc ctx sp ra fresh count.
    count < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word 0 /\
          read RSP s = sp /\ read (memory :> bytes64 sp) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word(bitval fresh) /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word count)
     (\s. (read RIP s = ra /\ read RSP s = word_add sp (word 8) /\ read RAX s = word 0) \/
          (read RIP s = word_sub (word pc) (word 14956) /\ read RSP s = sp /\
           ~fresh /\ count = 0))
     ht_sm_return_frame`;;

let HT_OG_FINISH = prove
 (ht_og_finish_spec,
  MAP_EVERY X_GEN_TAC [`pc:num`;`ctx:int64`;`u:int64`;`ra:int64`;`fresh:bool`;`count:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`pc:num`;`ctx:int64`;`u:int64`;`ra:int64`;`word(bitval fresh):int64`;
    `word count:int64`] HT_OG_END) THEN
  ASM_SIMP_TAC[GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  BOOL_CASES_TAC `fresh:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HT_OUTER_VERDICT = prove
 (`!env goal tys tms db ns pending r.
    ht_drive_verdict ([],goal) (ht_finish_state (tys,tms,db,ns,pending)) r ==>
    ht_outer_verdict (MAP ht_fp_exact env,[],goal) (ht_opaque_finish (env,F,tys,tms,db,ns,pending)) r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_verdict;HT_FP_EXACT;UNWIND_THM1;ht_drive_verdict;ht_opaque_finish;ht_finish_state] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind]);;

let ht_outer_eof_route_spec =
 `!pc stack ctx state_ok keep goal env rest fresh root a tys tms db ns pending.
    ht_export_contract T pc stack ctx state_ok keep ([],goal) /\
    (!s. keep s ==> bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
                    ht_outer_position ctx root env rest fresh s) /\
    LENGTH rest < 2 EXP 64 /\
    ht_policy_live T (tys,tms,db,ns,pending) /\ ht_drive_region a [] pc stack ==>
    hoare x86
     (\s. ht_outer_call a [] 0 pc stack ctx 77 s /\ state_ok a [] (tys,tms,db,ns,pending) s)
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc+77) /\
          read RSP s = stack /\ keep s /\
          (read RAX s = word 0 \/ rest = [] /\
           ht_outer_verdict (MAP ht_fp_exact env,[],goal) (ht_opaque_finish (env,fresh,tys,tms,db,ns,pending)) (read RAX s)))`;;

let HT_OUTER_EOF_ROUTE = prove
 (ht_outer_eof_route_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_export_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "keep")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame") (CONJUNCTS_THEN2 (LABEL_TAC "eof") (K ALL_TAC))))
    (CONJUNCTS_THEN2 (LABEL_TAC "extra") STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_call])
    (fun h -> ASSUME_TAC h THEN USE_THEN "keep" (fun th ->
      let k = MATCH_MP th h in ASSUME_TAC k THEN USE_THEN "extra" (fun ex ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_position] (MATCH_MP ex k)))))) THEN
  MP_TAC(SPECL [`pc+15185`;`ctx:int64`;`word_sub stack (word 8):int64`;`word(pc+77):int64`;
    `fresh:bool`;`LENGTH(rest:(string#term option)list)`] HT_OG_FINISH) THEN
  ASM_REWRITE_TAC[HT_OG_FINISH_OFFSET;WORD_RULE `word_add (word_sub x y) y:int64 = x`;LENGTH_EQ_NIL] THEN
  DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "exit")
    (fun h -> MP_TAC(MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME) h))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun h -> USE_THEN "frame" (fun f ->
    STRIP_ASSUME_TAC (MATCH_MP f h))) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(keep:x86state->bool) t` ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  REMOVE_THEN "exit" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM bytes_loaded];ALL_TAC] THEN
  USE_THEN "eof" (fun th -> FIRST_ASSUM (fun l -> FIRST_ASSUM (fun r ->
    HT_CALL_TAC(MATCH_MP th (CONJ l r))))) THENL
   [ASM_SIMP_TAC[ht_drive_call;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM bytes_loaded;GSYM ht_input] THEN
    ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_SIMP_TAC[HT_OUTER_VERDICT]);;
