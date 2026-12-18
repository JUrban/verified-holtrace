(* The header, descriptor rows, table invariant and outer return word
   are live at each call site. *)
needs "../../proof/avector_frame.ml";;

let ht_av_count = `LENGTH(vs:string list)`;;

let ht_av_restore h =
  ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_av_frame;ht_claim_regs] h);;

let ht_av_frame_push =
  FIRST_ASSUM (ht_av_restore o MATCH_MP
    (SPECL [`stack:int64`;`arr:int64`;ht_av_count] HT_AV_PUSH)) THEN
  MP_TAC(SPEC_ALL HT_AV_KEEP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_av_env])];;

let ht_av_after u =
  MATCH_MP_TAC HT_AV_TRANS THEN EXISTS_TAC u THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AV_STATIC THEN ASM_REWRITE_TAC[ht_chn_regs];;

let ht_av_start =
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AV_ROOM) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_av_site]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_av_env]);;

let ht_av_head_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row.
    ht_av_site pc stack arr layout a xs row (LENGTH vs) ==>
    ensures x86
     (\s. ht_av_env pc stack ra layout prior old tys tms a xs vs row s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R12 s = word(LENGTH vs) /\ read R13 s = row)
     (\s. read RIP s = word(pc+11) /\ read RSP s = stack /\
          read RAX s = if ht_ordered_names vs then word 1 else word 0)
     (ht_av_frame stack arr (LENGTH vs))`;;

let HT_AV_HEAD = prove
 (ht_av_head_spec,
  ht_av_start THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`row:int64`;ht_av_count] HT_AV_OPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_av_frame_push THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AV_ORDER_BYTES) THEN
  MP_TAC(SPECL [`pc+183`;`word_sub stack (word 8):int64`;`word(pc+11):int64`;`row:int64`;
    `a:int64`;`xs:byte list`;`vs:string list`] HT_ORDERED_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
    [ht_ord_exit;WORD_RULE `word_add (word_sub x y) y = x`]) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  ht_av_after `t:x86state`);;

let ht_av_lookup_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row.
    ht_av_site pc stack arr layout a xs row (LENGTH vs) ==>
    ensures x86
     (\s. ht_av_env pc stack ra layout prior old tys tms a xs vs row s /\
          read RIP s = word(pc+11) /\ read RSP s = stack /\ read RAX s = word 1 /\
          read RBX s = FST layout /\ read RBP s = arr /\ read R12 s = word(LENGTH vs) /\ read R13 s = row)
     (ht_va_output layout prior old tys tms (word_sub stack (word 8)) (word(pc+21)) arr vs)
     (ht_av_frame stack arr (LENGTH vs))`;;

let HT_AV_LOOKUP = prove
 (ht_av_lookup_spec,
  ht_av_start THEN
  MP_TAC(SPEC_ALL HT_AV_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_av_frame_push THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AV_ARGS_BYTES) THEN
  MP_TAC(INST [`pc+256`,`pc:num`;`word_sub stack (word 8):int64`,`stack:int64`;
      `word(pc+21):int64`,`ra:int64`] (SPEC_ALL HT_VA_CONTRACT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AV_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AV_NESTED THEN ASM_REWRITE_TAC[]);;
