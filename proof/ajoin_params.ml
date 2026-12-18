(* The parameter vector is the tail of the decoded rows starting
   immediately after the operator and its two bijection names. *)
needs "../../proof/ajoin_start.ml";;

let ht_aj_fields = new_definition
 `ht_aj_fields (name:string) absn repn vs = CONS name (CONS absn (CONS repn vs))`;;

let HT_AJ_FIELDS_LENGTH = prove
 (`!name absn repn vs. LENGTH (ht_aj_fields name absn repn vs) = 3 + LENGTH vs`,
  REWRITE_TAC[ht_aj_fields;LENGTH] THEN ARITH_TAC);;

let HT_AJ_DECODE = prove
 (`!pc stack policy ds tys tms db a bs buf k s.
    ht_ai_result (word_sub stack (word 16)) (word(pc+7)) policy ds tys tms db a bs buf k s ==>
    read RIP s = word(pc+7) /\ read RSP s = word_sub stack (word 8) /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
     ?u j ty p name absn repn vs i zs.
       ht_ai_fact policy ds tys tms db bs u j ty p (ht_aj_fields name absn repn vs) /\
       ht_slot tms j p /\ i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
       ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
       read R14 s = word u /\ read RBP s = word j /\ read R12 s = word(3 + LENGTH vs))`,
  REWRITE_TAC[ht_ai_result;WORD_RULE `word_add (word_sub (x:int64) (word 16)) (word 8) = word_sub x (word 8)`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ai_fact]) THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`ty:type`;`p:term`;`opname:string`;`absname:string`;
    `repname:string`;`vs:string list`;`SUC(LENGTH(prefix:byte list))`;`zs:byte list`] THEN
  UNDISCH_TAC `fields = CONS (opname:string) (CONS absname (CONS repname vs))` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ht_aj_fields;HT_AJ_FIELDS_LENGTH]) THEN
  UNDISCH_TAC `bs = APPEND (prefix:byte list) (CONS (word 93) zs)` THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[GSYM ht_aj_fields;HT_AJ_FIELDS_LENGTH] THEN
  REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let HT_AJ_TAIL = prove
 (`!pc stack a bs tbl ctx layout buf arr k i zs name absn repn vs s.
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
    ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s ==>
    ?d rest.
      ht_pa_site (pc+836) (word_sub stack (word 8)) arr layout d rest
        (word_add buf (word 48)) (LENGTH vs) /\
      ht_ds_rows d rest vs (word_add buf (word 48)) s`,
  REWRITE_TAC[ht_aj_fields] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_SUFFIX) THEN
  MAP_EVERY EXISTS_TAC [`word_add a (word(i+LENGTH(pre:byte list))):int64`;`rest:byte list`] THEN
  ASM_REWRITE_TAC[WORD_ADD;WORD_ADD_ASSOC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  MATCH_MP_TAC HT_AJ_PARAM_SITE THEN MAP_EVERY EXISTS_TAC
    [`bs:byte list`;`tbl:int64`;`ctx:int64`;`k:num`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `i + LENGTH(zs:byte list) <= LENGTH(bs:byte list)` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC);;

let ht_aj_params_spec =
 `!pc stack a bs tbl ctx layout buf arr k i zs name absn repn vs u j p tys tms.
    ht_aj_site pc stack a bs tbl ctx layout buf arr k /\
    i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
    ht_slot tms j p /\ LENGTH tms < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ajoin_mc /\ read RIP s = word(pc+7) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = arr /\
          read RAX s = word 1 /\ read RBX s = ctx /\ read R13 s = buf /\
          read R12 s = word(3 + LENGTH vs) /\ read RBP s = word j /\ read R14 s = word u /\
          ht_decls layout tys tms s /\
          ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s)
     (\s. read R13 s = word_add buf (word 48) /\ read R12 s = word(LENGTH vs) /\
          ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
          ht_pa_result (word_sub stack (word 8)) (word(pc+26)) j (word u) layout
            (\i:num x:type. F) (\i:num x:term. F) tys tms vs p s)
     (ht_aj_frame layout stack buf arr k)`;;

let ht_aj_rows s t =
  MP_TAC(INST [s,`s:x86state`;t,`t:x86state`;
    `ht_aj_fields name absn repn vs`,`fields:string list`] (SPEC_ALL HT_AJ_AFTER_ROWS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_AJ_FIELDS_LENGTH] THEN MATCH_MP_TAC HT_AJ_AFTER;DISCH_TAC];;

let ht_aj_known =
 [`(\i:num x:type. F)`,`prior:num->type->bool`;`(\i:num x:term. F)`,`old:num->term->bool`];;

let HT_AJ_PARAMS = prove
 (ht_aj_params_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aj_site]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_REGION) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_aj_room]) THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int64,1965) (word_sub stack (word 8),8)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(INST [ht_av_count,`n:num`] (SPEC_ALL HT_AJ_CALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_AJ_CALL_KEEP)) THEN
  SUBGOAL_THEN `ht_aj_frame layout stack buf arr k s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AJ_PRE_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_ajoin_mc` (ASSUME_TAC o MATCH_MP HT_AJ_PARAM_BYTES) THENL
   [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(word_sub stack (word 8):int64,8)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_AJOIN_EXEC;ALL];ALL_TAC] THEN
  ht_aj_rows `s:x86state` `t:x86state` THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`t:x86state`,`s:x86state`] (SPEC_ALL HT_AJ_TAIL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST ([`pc+836`,`pc:num`;`word_sub stack (word 8):int64`,`stack:int64`;
    `word(pc+26):int64`,`ra:int64`;`word u:int64`,`r:int64`;`d:int64`,`a:int64`;
    `rest:byte list`,`xs:byte list`;`word_add buf (word 48):int64`,`row:int64`] @ ht_aj_known)
    (SPEC_ALL HT_APARAM_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[HT_KNOWN_EMPTY] THEN MATCH_MP_TAC HT_FRAME THEN
    MAP_EVERY EXISTS_TAC [`ht_regions layout`;`[(word_sub stack (word 8):int64,8)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_DECLS_FOOTPRINT];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o GEN_REWRITE_RULE I [ht_pa_frame]) THEN
  ht_aj_rows `t:x86state` `w:x86state` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC ht_av_count THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AJ_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AJ_PARAM_FRAME THEN EXISTS_TAC ht_av_count THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
