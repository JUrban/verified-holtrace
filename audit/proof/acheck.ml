(* The complete guard for an A payload. Success returns all data for
   installation, including the operator number and argument-type ID. *)
needs "../../proof/acheck_names.ml";;

let ht_ck_result = new_definition
 `ht_ck_result stack ra layout prior old policy ds tys tms db a bs buf k pins s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/
     ?u j ty pred name absn repn vs i zs.
       ht_aj_fact policy ds tys tms db bs u j ty pred name absn repn vs /\
       i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
       ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
       read R14 s = word u /\ read RBP s = word j /\ read R12 s = word(LENGTH vs) /\ read R13 s = buf /\
       ht_known (ht_add_graph prior (val(read R11 s)) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s /\
       ht_nm_result stack ra (read R11 s) ds pins name absn repn s)`;;

let ht_acheck_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old pin pins rs base mark.
    ht_aj_gate region names live scratch (pc+339) (word_sub stack (word 8)) a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k /\
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit ==>
    ensures x86
     (\s. ht_ck_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_ck_tables ctx ds prior rs base mark pin pins s)
     (\s. ht_ck_result stack ra layout prior old policy ds tys tms db a bs buf k pins s /\
          ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_ck_tables ctx ds prior rs base mark pin pins s)
     (ht_ck_frame layout stack buf arr k)`;;

let ht_ck_end =
  SUBGOAL_THEN `ht_ck_frame layout stack buf arr k s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_CK_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CK_SMALL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`u:x86state`,`t:x86state`;`base:int64`,`p:int64`] (SPEC_ALL HT_CK_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN (vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
       `ht_proof_store ctx cells ends room limit tms db u`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_CK_PROOF THEN MAP_EVERY EXISTS_TAC [`stack:int64`;`t:x86state`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ck_clear]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ck_result];;

let HT_ACHECK_MACHINE = prove
 (ht_acheck_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_CK_PAYLOAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ck_entry]) THEN
  MP_TAC(INST [`base:int64`,`p:int64`] (SPEC_ALL HT_CK_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_aj_known_result;HT_NM_STACK] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_aj_known_result`)) THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_CK_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_CK_BRANCH))) THEN ht_ck_end;ALL_TAC] THEN
  MP_TAC(INST [`base:int64`,`p:int64`;`read R11 t`,`id:int64`] (SPEC_ALL HT_CK_NAMES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ck_frame]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [ht_nm_result] h))) THEN
  ht_ck_end THEN ASM_CASES_TAC `read RAX u = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read R11 u = read R11 t` ASSUME_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_nm_frame]) THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`ty:type`;`p:term`;`name:string`;`absn:string`;
    `repn:string`;`vs:string list`;`i:num`;`zs:byte list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CK_KNOWN THEN
  MAP_EVERY EXISTS_TAC [`stack:int64`;`t:x86state`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ck_clear]) THEN ASM_REWRITE_TAC[]);;

let ht_ck_install = new_definition
 `ht_ck_install layout prior old policy ds tys tms db labels req a bs buf k
    (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list) s <=>
    ?u j ty pred name absn repn vs i zs f g rest.
     let index = ht_new_index ds name in
     let d = HSubset name index absn repn vs pred in
       read RAX s = word index /\ ht_indexed (CONS d ds) /\ ht_theory policy (CONS d ds) /\
       ht_full_record policy (CONS 65 (MAP val bs)) (ds,tys,tms,db,labels,req) =
         SOME(CONS d ds,tys,tms,db,labels,HIntroduce d (HD (ht_entry_facts d))) /\
       pins = CONS f (CONS g rest) /\ SND(FST f) = ht_mf_key absn /\ SND(FST g) = ht_mf_key repn /\
       ht_names_ready (CONS d ds) (MAP SND (MAP FST rest)) /\
       ht_aj_fact policy ds tys tms db bs u j ty pred name absn repn vs /\
       i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k /\
       ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
       read R14 s = word u /\ read RBP s = word j /\ read R12 s = word(LENGTH vs) /\ read R13 s = buf /\
       ht_known (ht_add_graph prior (val(read R11 s)) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s`;;

let HT_CK_NEXT = prove
 (`!stack ra layout prior old policy ds tys tms db labels req a bs buf k pins s.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_ck_result stack ra layout prior old policy ds tys tms db a bs buf k pins s ==>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ht_ck_install layout prior old policy ds tys tms db labels req a bs buf k pins s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ck_result] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `read RAX s = word 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(INST [`read R11 s`,`id:int64`;`labels:(num list)list`,`names:(num list)list`;
               `pred:term`,`p:term`;`name:string`,`n:string`;`absn:string`,`a:string`;`repn:string`,`r:string`]
             (SPEC_ALL HT_NM_INSTALL)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_ck_install;LET_DEF;LET_END_DEF] THEN
  let row = `f:(int64#byte list)#(int64#int16 list)#int64#int16 list` in
  MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`ty:type`;`pred:term`;`name:string`;`absn:string`;`repn:string`;
    `vs:string list`;`i:num`;`zs:byte list`;row;mk_var("g",type_of row);mk_var("rest",type_of ht_nm_pins)] THEN
  ASM_REWRITE_TAC[]);;

let ht_acheck_record_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old pin pins rs base mark labels req.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_aj_gate region names live scratch (pc+339) (word_sub stack (word 8)) a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k /\
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit ==>
    ensures x86
     (\s. ht_ck_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_ck_tables ctx ds prior rs base mark pin pins s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_ck_install layout prior old policy ds tys tms db labels req a bs buf k pins s) /\
          ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_ck_tables ctx ds prior rs base mark pin pins s)
     (ht_ck_frame layout stack buf arr k)`;;

let HT_ACHECK_RECORD = prove
 (ht_acheck_record_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  let post = rand(rator(rand(concl(SPEC_ALL HT_ACHECK_MACHINE)))) in
  EXISTS_TAC post THEN CONJ_TAC THENL
   [X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL HT_CK_NEXT) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC (SPEC_ALL HT_ACHECK_MACHINE) THEN ASM_REWRITE_TAC[]]);;
