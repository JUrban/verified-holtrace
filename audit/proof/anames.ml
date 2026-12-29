(* The name guard runs on one decoded descriptor. Success gives
   exactly the inputs of the A transition, including both byte keys. *)
needs "../../proof/anames_pins.ml";;

let ht_nm_result = new_definition
 `ht_nm_result stack ra id ds pins n a r s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ read R11 s = id /\ ~MEM n (MAP FST (ht_operators ds)) /\
     ?op ab rb more. ht_symbol (MAP val (op:byte list)) = SOME n /\
       read RAX s = ht_opnumber (LENGTH (ht_operators ds)) (MAP val op) /\
       ~(ht_opnumber (LENGTH (ht_operators ds)) (MAP val op) = word 0) /\
       MAP SND (MAP FST (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)) =
           CONS ab (CONS rb more) /\
       ht_symbol (MAP val ab) = SOME a /\ ht_symbol (MAP val rb) = SOME r)`;;

let ht_anames_spec =
 `!pc stack ra ctx buf pin pins ds prior rs p i ptr zs n a r vs id.
   ht_nm_site pc stack ctx buf pin pins ds rs ptr zs (CONS n (CONS a (CONS r vs))) ==>
   ensures x86
     (\s. ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs (CONS n (CONS a (CONS r vs))) s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R11 s = id)
     (ht_nm_result stack ra id ds pins n a r)
     (ht_nm_frame stack)`;;

let ht_nm_end t =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_nm_result] THEN ASM_REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL [ALL_TAC;MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
  TRY(MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

let ht_nm_bad t =
  HT_CHAIN_TAC(SPEC_ALL HT_NM_REJECT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_NM_GATE_FRAME))) THEN ht_nm_end t;;

let HT_ANAMES_MACHINE = prove
 (ht_anames_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ht_nm_site_tac THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_NM_PINS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ht_nm_live_tac `s:x86state` `t:x86state` THEN STRIP_TAC THENL [ht_nm_bad `t:x86state`;ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_NM_DIRECTORY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_nm_frame stack s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ht_nm_live_tac `s:x86state` `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `read RAX u = word 0` THEN ASM_REWRITE_TAC[] THENL [ht_nm_bad `u:x86state`;ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_directory]) THEN
  MP_TAC(INST [`LENGTH(ht_operators ds)`,`m:num`] (SPEC_ALL HT_NM_FINISH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [NONOVERLAPPING_TAC; ASM_ARITH_TAC];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN ht_nm_end `u:x86state` THEN
  ASM_CASES_TAC `ht_opnumber (LENGTH (ht_operators ds)) (MAP val (op:byte list)) = word 0` THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
    [`op:byte list`;`xs:byte list`;`ys:byte list`;`more:(byte list)list`] THEN ASM_REWRITE_TAC[]);;

let HT_NM_INSTALL = prove
 (`!policy ds tys tms db names req bs u j ty p n a r vs stack ra id pins s.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_aj_fact policy ds tys tms db bs u j ty p n a r vs /\
    ht_nm_result stack ra id ds pins n a r s /\ ~(read RAX s = word 0) ==>
    let k = ht_new_index ds n in
    let d = HSubset n k a r vs p in
    read RAX s = word k /\ read R11 s = id /\
    ht_indexed (CONS d ds) /\ ht_theory policy (CONS d ds) /\
    ht_full_record policy (CONS 65 (MAP val bs)) (ds,tys,tms,db,names,req) =
    SOME(CONS d ds,tys,tms,db,names,HIntroduce d (HD (ht_entry_facts d))) /\
    ?f g rest. pins = CONS f (CONS g rest) /\ SND(FST f) = ht_mf_key a /\
       SND(FST g) = ht_mf_key r /\ ht_names_ready (CONS d ds) (MAP SND (MAP FST rest))`,
  REWRITE_TAC[ht_nm_result;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_names_ready ds (MAP SND (MAP FST (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MP_TAC (SPEC_ALL HT_AJ_INSTALL) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `MAP SND (MAP FST (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)) =
    CONS ab (CONS rb more)` THEN STRUCT_CASES_TAC (ISPEC ht_nm_pins list_CASES) THEN
  REWRITE_TAC[MAP;NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC (ISPEC (mk_var("t",type_of ht_nm_pins)) list_CASES) THEN
  REWRITE_TAC[MAP;CONS_11;NOT_CONS_NIL] THEN ASM_MESON_TAC[HT_NAMES_KEY]);;
