(* The branch into the name guard uses the descriptor produced
   by the payload phase. Returning zero is allowed at either stage. *)
needs "../../proof/acheck_payload.ml";;

let HT_CK_LOCAL_TRANS = prove
 (`!stack s t u. ht_nm_frame stack s t /\ ht_nm_frame stack t u ==> ht_nm_frame stack s u`,
  REWRITE_TAC[ht_nm_frame;ht_protected] THEN MESON_TAC[]);;

let HT_CK_TABLES_KEEP = prove
 (`!pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit prior p mark s t.
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit /\
    ht_ck_tables ctx ds prior rs p mark pin pins s /\ ht_nm_frame stack s t ==>
    ht_ck_tables ctx ds prior rs p mark pin pins t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ck_frame layout stack buf arr k s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_CK_SMALL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_ck_clear;ht_ck_tables;ht_ck_frame;ALLPAIRS]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ht_ck_tables] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`] THEN
  MAP_EVERY EXISTS_TAC [`ht_ck_writes layout stack buf arr k`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;ALLPAIRS]);;

let ht_ck_names_spec =
 `!pc stack ra a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit prior p mark
    i zs name absn repn vs id.
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit /\
    i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_acheck_mc /\ read RIP s = word(pc+5) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RBX s = ctx /\ read R13 s = buf /\
          read R11 s = id /\ read RAX s = word 1 /\ ht_ck_tables ctx ds prior rs p mark pin pins s /\
          ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s)
     (\s. ht_nm_result stack ra id ds pins name absn repn s /\
          ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s)
     (ht_nm_frame stack)`;;

let ht_ck_names_args =
 [`pc+11`;`stack:int64`;`ra:int64`;`ctx:int64`;`buf:int64`;`pin:int64`;ht_nm_pins;
  `ds:ht_entry list`;`prior:num->type->bool`;`rs:(int64#num)list`;`p:int64`;`mark:num`;
  `word_add a (word i):int64`;`zs:byte list`];;

let ht_ck_fields = `ht_aj_fields name absn repn vs`;;

let HT_CK_NAMES = prove
 (ht_ck_names_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  MP_TAC(INST [ht_ck_fields,`fields:string list`] (SPEC_ALL HT_CK_NAMES_SITE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HT_AJ_FIELDS_LENGTH];DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ht_aj_fields])] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_CK_GO) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_CK_BRANCH))) THEN
  MP_TAC(SPECL [`pc:num`;`s:x86state`;`t:x86state`;`name:string`;`absn:string`;`repn:string`;
                `vs:string list`;`word_add a (word i):int64`;`zs:byte list`;`buf:int64`] HT_CK_SWITCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_CK_TABLES_KEEP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_ck_tables])] THEN
  SUBGOAL_THEN (list_mk_comb(`ht_nm_live`,ht_ck_names_args @ [ht_ck_fields;`t:x86state`])) ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_nm_frame;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_nm_live;ht_aj_fields;READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  MP_TAC(SPECL (ht_ck_names_args @ [`name:string`;`absn:string`;`repn:string`;`vs:string list`;`id:int64`])
     HT_ANAMES_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_aj_fields]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_ck_names_args @ [ht_ck_fields;`t:x86state`;`u:x86state`]) HT_NM_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_aj_fields];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_nm_live])] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_CK_LOCAL_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
