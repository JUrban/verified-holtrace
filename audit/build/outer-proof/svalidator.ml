(* The S path with the same database convention as the driver. The
   newest sequent is still private. Every parent is in the old tail. *)
needs "../outer-proof/sview.ml";;

let ht_sa_rule_spec =
 `!pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i
       used db ws nb tb names ts ks cap tbl ps ra j h q.
    ht_distance (LENGTH db) i j /\ ht_pair_slots tms ps il /\
    LENGTH db < 2 EXP 64 /\ 2 * LENGTH ps < 2 EXP 64 ==>
    ensures x86
     (\s. ht_sa_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends
          i (LENGTH db) used (CONS (h,q) db) ws nb tb names ts ks cap tbl s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
          ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step (HInst j il) db (h,q)))
     (ht_sr_post stack p il)`;;

let ht_sa_safe_args =
  let vs,_ = strip_forall(concl HT_SA_FIRST) in
  let db = `db:(term list#term)list` in
  map (subst [mk_comb(`LENGTH:(term list#term)list->num`,db),`n:num`;
      `CONS (h,q) (db:(term list#term)list)`,db]) vs;;

let ht_sa_base_tm = list_mk_comb(`ht_sa_safe`,ht_sa_safe_args);;

let HT_SA_RULE = prove
 (ht_sa_rule_spec,
  let db = `db:(term list#term)list` and n = `LENGTH(db:(term list#term)list)` in
  let safe = ASSUME ht_sa_base_tm in
  let live = MATCH_MP HT_SA_FIRST safe in
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_distance] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SA_DATA live) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sa_live] live) THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SA_IMAGE live) THEN
  MP_TAC(SPECL [db;`i:num`] HT_BINARY_PARENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `a:term list`
      (X_CHOOSE_THEN `l:term` (STRIP_ASSUME_TAC o REWRITE_RULE
        [ASSUME `LENGTH(db:(term list#term)list) - 1 - i = j`])))] THEN
  let select i h q =
    MP_TAC(SPECL (ht_sa_safe_args @ [`f:ht_local->int64`;`g:int64->ht_local`;i;h;q]) HT_SA_SELECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SLOT_CONS] THEN ASM_ARITH_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_range]) ASSUME_TAC)))] in
  select `i:num` `a:term list` `l:term` THEN select n `h:term list` `q:term` THEN
  let endpoints =
    [`ht_sa_start ends i s`;`ht_sa_end ends i s`;
     `ht_sa_start ends (LENGTH(db:(term list#term)list)) s`;
     `ht_sa_end ends (LENGTH(db:(term list#term)list)) s`] in
  MP_TAC(SPECL (ht_sa_safe_args @ endpoints) HT_SA_SITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_boundary;READ_COMPONENT_COMPOSE;GSYM ht_cell];DISCH_TAC] THEN
  let roots = `ht_sa_roots (ht_protected (ht_sr_area stack p il) s) slots cache nodes` in
  MP_TAC(SPECL (map (subst [roots,`roots:int64->ht_local->bool`;n,`n:num`])
     (fst(chop_list 19 ht_sr_site_args)) @ endpoints @
     [`ps:(num#num)list`;`tb:int64`;`ra:int64`;db;`j:num`;`a:term list`;
      `l:term`;`h:term list`;`q:term`;`f:ht_local->int64`]) HT_SRULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY (REWRITE_TAC[ht_sa_start;GSYM DIMINDEX_64] THEN MATCH_ACCEPT_TAC VAL_BOUND) THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `s:x86state` o REWRITE_RULE[ensures]) THEN ASM_REWRITE_TAC[]]);;

let ht_si_place = new_definition
 `ht_si_place pc stack p count <=>
    16*count <= 2 EXP 64 /\
    nonoverlapping (word(pc+185),96) (p,16*count) /\
    nonoverlapping (word(pc+359),451) (ht_sc_area stack 3145808) /\
    nonoverlapping (p,16*count) (ht_sc_area stack 3145808) /\
    nonoverlapping (stack,8) (p,16*count)`;;

let ht_si_writes = new_definition
 `ht_si_writes stack p count = [(p:int64,16*count);ht_sc_area stack 3145808]`;;

let ht_si_view = new_definition
 `ht_si_view pc stack ctx tms db cells ends i p count s <=>
    ht_si_place pc stack p count /\
    ?slots cache wire base masks nodes named types used ws nb tb names ts ks cap tbl.
      !t. ht_protected (ht_si_writes stack p count) s t ==>
       ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i
          (LENGTH db - 1) used db ws nb tb names ts ks cap tbl t /\
       (!j. j <= LENGTH db ==> ht_boundary ends j t = ht_boundary ends j s)`;;

let ht_si_frame = new_definition
 `ht_si_frame stack p count s t <=>
    ht_claim_regs s t /\ ht_protected (ht_si_writes stack p count) s t`;;

let ht_s_validator_spec =
 `!pc stack ctx ra tms tys db cells ends i y r ps p h q.
    ht_saved_rule tys tms (LENGTH db) 83 i y ps r /\
    LENGTH db < 2 EXP 64 /\ 2 * LENGTH ps < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_srule_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RBX s = ctx /\ ht_queued ctx 83 i y s /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
          ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s /\
          ht_si_view pc stack ctx tms (CONS (h,q) db) cells ends i p (LENGTH ps) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step r db (h,q)))
     (ht_si_frame stack p (LENGTH ps))`;;

let HT_S_VALIDATOR = prove
 (ht_s_validator_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_saved_rule;ARITH_EQ;ensures;ht_si_view;ht_si_place;
     ht_si_frame;ht_si_writes;LENGTH;ARITH_RULE `SUC n - 1 = n`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `il:(term#term)list`
    STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ps:(num#num)list`;`il:(term#term)list`;`tms:term list`;`p:int64`;`s:x86state`]
    HT_SB_INPUT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_SA_RULE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ensures;ht_sa_safe;ht_sr_post;ht_sr_area] THEN
  DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]);;
