(* The payload phase can allocate internal type keys. Its proof
   retains every earlier term and type, including the operator stamps. *)
needs "../../proof/acheck_frame.ml";;

let ht_ck_payload_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old pin pins rs.
    ht_aj_gate region names live scratch (pc+339) (word_sub stack (word 8)) a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k /\
    ht_ck_clear pc stack a bs tbl ctx layout buf arr k pin pins ds rs cells ends room limit ==>
    ensures x86
     (\s. ht_ck_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s)
     (\s. ht_aj_known_result (word_sub stack (word 8)) (word(pc+5)) layout prior old
              policy ds tys tms db a bs buf k s /\
          ht_proof_store (FST layout) cells ends room limit tms db s)
     (ht_ck_frame layout stack buf arr k)`;;

let HT_CK_PAYLOAD = prove
 (ht_ck_payload_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_ck_clear]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`LENGTH(tys:type list)`,`nt:num`;`LENGTH(tms:term list)`,`nm:num`;
      `LENGTH(db:((term list)#term)list)`,`nth:num`] (SPEC_ALL HT_CK_OPEN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP HT_CK_PUSH)) THEN
  MP_TAC(INST [`pc+339`,`pc:num`;`word_sub stack (word 8):int64`,`stack:int64`;
    `word(pc+5):int64`,`ra:int64`] (SPEC_ALL HT_AJOIN_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MATCH_MP_TAC HT_CK_KNOWN;MATCH_MP_TAC HT_CK_PROOF] THEN
    MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_CK_TRANS THEN EXISTS_TAC `t:x86state` THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_CK_SMALL;MATCH_MP_TAC HT_CK_AJOIN] THEN ASM_REWRITE_TAC[]);;

let HT_CK_SWITCH = prove
 (`!pc s t n a r vs ptr zs buf.
    read memory t = read memory s /\ bytes_loaded s (word pc) ht_acheck_mc /\
    ht_ds_rows ptr zs (ht_aj_fields n a r vs) buf s ==>
    bytes_loaded t (word(pc+11)) ht_anames_mc /\
    ht_ds_rows ptr zs (CONS n (CONS a (CONS r vs))) buf t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_CK_NAMES_BYTES THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
    MP_TAC(SPECL [`ht_aj_fields n a r vs`;`ptr:int64`;`zs:byte list`;`buf:int64`]
      HT_DS_ROWS_FOOTPRINT) THEN REWRITE_TAC[ht_footprint] THEN
    DISCH_THEN (MP_TAC o SPECL [`s:x86state`;`t:x86state`]) THEN
    ASM_REWRITE_TAC[ht_agrees;READ_COMPONENT_COMPOSE;ht_aj_fields] THEN
    ASM_MESON_TAC[ht_aj_fields]]);;
