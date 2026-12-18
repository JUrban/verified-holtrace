(* The introduction advances the symbol cursor. Its claim advances
   the proof archive. Neither path changes the term dictionaries. *)
needs "../../proof/outer_readers.ml";;

let ht_outer_publish_place = new_definition
 `ht_outer_publish_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc writes <=>
    ht_outer_exit_clear a bs pc stack writes /\
    ht_outer_fixed_clear pc (FST layout) root pins ptr ws writes /\
    ht_outer_base_clear pc stack (FST layout) classes base cap lb lc lh ids writes /\
    ht_link_clear pool layout writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),8)) writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 400),8)) writes`;;

let ht_outer_publish_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s writes t env' rest' fresh' db'.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc whole goal /\
    ht_outer_publish_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc writes /\
    ht_outer_suffix a bs u input /\ ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s /\
    pending = NONE /\ (val c = 67 \/ val c = 116) /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t /\
    (read RAX t = word 0 \/
      ht_fp_progress whole env' rest' /\
      ht_opaque_advance (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending) =
        SOME(env',fresh',tys,tms,db',ns,NONE) /\
      ht_outer_position (FST layout) root env' rest' fresh' t /\
      ht_od_table symbols nc env' tms t /\
      ht_proof_store (FST layout) cells ends room limit tms db' t /\
      read (memory :> bytes64 (word_add (FST layout) (word 176))) t = word(LENGTH db')) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) t`;;

let HT_OUTER_PUBLISH = prove
 (ht_outer_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_publish_place;ht_outer_arrived;HT_OUTER_SPLIT;ht_outer_extra] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (fun h ->
    ASSUME_TAC (CONJUNCT1(CONJUNCT2(MATCH_MP HT_OUTER_STASH h))) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_VIEW] h)) THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ht_outer_fixed]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_fixed`) h)))) THEN
  MP_TAC(SPECL (ht_outer_back_args `writes:(int64#num)list`) HT_OUTER_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_eq(lhand(concl h)) &&
    lhs(lhand(concl h)) = `read RAX t:int64` then DISJ_CASES_THEN STRIP_ASSUME_TAC h
    else failwith "status") THENL
   [MATCH_MP_TAC HT_OUTER_REJECT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `read RAX t = word 0`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `pending:ht_rule option`
    then SUBST_ALL_TAC h else failwith "pending") THEN
  MATCH_MP_TAC HT_OUTER_PASS THEN
  MAP_EVERY EXISTS_TAC [`env':(string#term)list`;`rest':(string#term option)list`;`fresh':bool`;`tys:type list`;
   `tms:term list`;`db':(term list#term)list`;`ns:(num list)list`;`NONE:ht_rule option`;
   `read RAX t:int64`] THEN ASM_REWRITE_TAC[HT_OUTER_VIEW;ht_outer_extra] THEN
  MP_TAC(ISPECL (map (fun i -> el i ht_outer_prefix_args) (3--16) @ ht_outer_row) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let w = `writes:(int64#num)list` and s = `s:x86state` in
  let keep off =
    MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),off);w;s;`t:x86state`] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] in
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ps:(num#num)list` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_OUTER_BASE_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_stash;option_DISTINCT] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_stash`)) THEN
    REWRITE_TAC[ht_stash] THEN keep `word 152:int64` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_proof_store] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_proof_store` && rand(concl th) = `t:x86state`)) THEN
    MATCH_MP_TAC (ARITH_RULE `LENGTH(db':(term list#term)list) <= limit /\ limit < 2 EXP 61 ==>
       LENGTH db' < 2 EXP 64`) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OUTER_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_outer_tag] THEN keep `word 400:int64` THEN RULE_ASSUM_TAC(REWRITE_RULE[ht_outer_tag]) THEN ASM_REWRITE_TAC[]]);;
