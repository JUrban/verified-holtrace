(* Decode and validate the term slot on the unpinned path. *)
needs "../outer-proof/opaque_read_slot.ml";;
needs "../../proof/flex_compare.ml";;

let ht_fz_aux_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr names types nodes tms a bs b ys tbl name env.
    ensures x86
     (\s. ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr [] names types nodes tms s /\
          ht_fz_more intro stack ctx pin name env tms names types nodes s /\
          ht_ox_source intro pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc + (if intro then 422 else 607)) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 523 else 655)) /\
           ?i tm. read R14 s = word i /\ ht_slot tms i tm /\ ht_fx_valid intro env name tm /\
               ht_decode_slot (LENGTH tms) (MAP val bs) = SOME(i,if intro then MAP val ys else [])))
     (ht_oc_saved stack)`;;

let HT_FZ_AUX = prove
 (ht_fz_aux_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`ctx:int64`;`pin:int64`;`a:int64`;
    `bs:byte list`;`b:int64`;`ys:byte list`;`tbl:int64`;`LENGTH(tms:term list)`] HT_OX_READ) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OP_TERM) THEN
  let p = `EL (LENGTH(tms:term list)-1-i) tms` in
  SUBGOAL_THEN `ht_slot tms i (EL (LENGTH(tms:term list)-1-i) tms)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_slot];ALL_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`tms:term list`;`i:num`;p;`name:string`;`env:(string#term)list`] HT_FZ_COMPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_oc_saved;ht_claim_regs](ASSUME `ht_oc_saved stack s t`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MATCH_MP_TAC HT_OX_ADVANCE;MATCH_MP_TAC HT_FZ_ADVANCE] THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC;CONJ_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;p] THEN ASM_REWRITE_TAC[];ALL_TAC]] THEN
  MATCH_MP_TAC HT_OX_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_fz_valid = new_definition
 `ht_fz_valid intro env name (ws:int16 list) tm <=>
    MAP val ws = ht_expected_term tm \/ ws = [] /\ ht_fx_valid intro env name tm`;;

let ht_fz_match_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms a bs b ys tbl name env.
    (ws = [] \/ ?goal. MAP val ws = ht_expected_term goal) ==>
    ensures x86
     (\s. ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_fz_more intro stack ctx pin name env tms names types nodes s /\
          ht_ox_source intro pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc + (if intro then 422 else 607)) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 523 else 655)) /\
           ?i tm. read R14 s = word i /\ ht_slot tms i tm /\ ht_fz_valid intro env name ws tm /\
               ht_decode_slot (LENGTH tms) (MAP val bs) = SOME(i,if intro then MAP val ys else [])))
     (ht_oc_saved stack)`;;

let HT_FZ_MATCH = prove
 (ht_fz_match_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  let hdargs = [`intro:bool`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`] in
  let args = [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `tms:term list`;`a:int64`;`bs:byte list`;`b:int64`;`ys:byte list`;`tbl:int64`] in
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `goal:term` ASSUME_TAC)) THENL
   [HT_CHAIN_TAC(SPECL (hdargs @ args @ [`name:string`;`env:(string#term)list`]) HT_FZ_AUX);
    FIRST_ASSUM (fun h -> HT_CHAIN_TAC(MATCH_MP (SPECL
      (hdargs @ [`ws:int16 list`] @ args @ [`goal:term`]) HT_OX_MATCH) h))] THEN
  (ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
   MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]) THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`tm:term`];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`goal:term`]] THEN
  ASM_REWRITE_TAC[ht_fz_valid]);;
