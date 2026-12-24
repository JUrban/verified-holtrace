(* The guard's logical extension becomes a live extension only after
   both type construction and the capacity-checked writes succeed. *)
needs "../../proof/ainstall_write.ml";;

let ht_al_success = new_definition
 `ht_al_success ctx layout policy ds tys tms db labels req prior old rs
    p q pin pins mark cap a bs s <=>
    ?name absn repn vs pred f g rest.
      let d = HSubset name (ht_new_index ds name) absn repn vs pred in
      ht_indexed (CONS d ds) /\ ht_theory policy (CONS d ds) /\
      ht_full_record policy (CONS 65 (MAP val bs)) (ds,tys,tms,db,labels,req) =
        SOME(CONS d ds,tys,tms,db,labels,HIntroduce d (HD (ht_entry_facts d))) /\
      pins = CONS f (CONS g rest) /\ SND(FST f) = ht_mf_key absn /\ SND(FST g) = ht_mf_key repn /\
      ht_names_ready (CONS d ds) (MAP SND (MAP FST rest)) /\
      ht_al_done ctx layout ds d tys tms prior old rs p q pin rest mark cap a (LENGTH bs) s`;;

let ht_al_tail_room = new_definition
 `ht_al_tail_room pc stack ctx layout ds tms rs p q pin pins cap a bs buf k <=>
    ht_al_room pc stack ctx layout rs pin pins a bs buf k /\
    LENGTH(ht_operators ds) <= cap /\ cap + 2 < 2 EXP 64 /\
    LENGTH(tms:term list) < 2 EXP 64 /\ k < 2 EXP 64 /\ LENGTH bs < 2 EXP 64 /\
    (LENGTH(ht_operators ds) < cap ==> ht_al_put pc stack ctx layout p q buf rs pin pins a (LENGTH bs))`;;

let HT_AL_OPERANDS = prove
 (`!policy ds tys tms db bs u j ty pred name absn repn vs.
    ht_aj_fact policy ds tys tms db bs u j ty pred name absn repn vs /\ LENGTH tms < 2 EXP 64 ==>
    ht_slot tys u ty /\ ht_slot tms j pred /\ typeof pred = Fun ty Bool /\ j < 2 EXP 64`,
  REWRITE_TAC[ht_aj_fact;ht_ai_fact;ht_slot] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_al_finish_spec =
 `!pc stack ra ctx layout policy ds tys tms db labels req prior old rs
   p q pin pins mark cap a bs buf k.
    ht_al_tail_room pc stack ctx layout ds tms rs p q pin pins cap a bs buf k ==>
    ensures x86
     (\s. read RIP s = word(pc+5) /\ read RSP s = stack /\
          ht_al_live pc stack ra ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64))
            pin pins mark cap s /\
          ht_ck_install layout prior old policy ds tys tms db labels req a bs buf k pins s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_al_success ctx layout policy ds tys tms db labels req
             prior old rs p q pin pins mark cap a bs s))
     (ht_al_frame (APPEND (ht_al_types layout stack) (ht_aw_writes ctx p q)))`;;

let ht_al_ptrs =
 [`word_add p (word 32):int64`,`p:int64`;`word_add q (word 64):int64`,`q:int64`];;

let ht_al_bad_tac t off =
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_live] o check (fun h -> rand(concl h) = t)) THEN
  HT_CHAIN_TAC (REWRITE_RULE[] (INST [off,`off:num`] (SPEC_ALL HT_AL_BAD))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AL_DROP THEN MATCH_MP_TAC HT_AL_TAIL THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[];;

let HT_AL_FINISH = prove
 (ht_al_finish_spec,
  REWRITE_TAC[ht_al_tail_room;ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_ck_install]) THEN
  MP_TAC(SPEC_ALL HT_AL_OPERANDS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_AL_INDEX) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let idx = `ht_new_index ds name`,`idx:num` in
  MP_TAC(INST (idx::ht_al_ptrs) (SPEC_ALL HT_AL_CONSTRUCT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL [ht_al_bad_tac `t:x86state` `15`;ALL_TAC] THEN
  HT_CHAIN_TAC (INST (idx::ht_al_ptrs) (SPEC_ALL HT_AL_PASS_MACHINE)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [idx;`LENGTH(bs:byte list)`,`len:num`] (SPEC_ALL HT_AL_WRITE)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (SUBST_ALL_TAC o check(fun h -> lhs(concl h) = ht_nm_pins)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (SUBST_ALL_TAC o check(fun h -> lhs(concl h) = ht_nm_pins)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN REWRITE_TAC[ht_al_success;LET_DEF;LET_END_DEF] THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`absn:string`;`repn:string`;`vs:string list`;`pred:term`;
      ht_al_row;mk_var("g",type_of ht_al_row);ht_al_rest] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_AL_JOIN THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AL_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;
