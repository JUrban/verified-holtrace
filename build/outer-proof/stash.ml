(* The pending opcode and two positions stay in the context. A substitution
   can additionally own a list of physical slot pairs in separate storage. *)
needs "../outer-proof/queue_route.ml";;

let ht_stash = new_definition
 `ht_stash ctx (tys,tms,db:(term list#term)list,ns:(num list)list,pending) ps s <=>
    LENGTH db < 2 EXP 64 /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    ((pending = NONE /\ ps = [] /\
      read (memory :> bytes64 (word_add ctx (word 152))) s = word 0) \/
     (?k x y r. pending = SOME r /\ k < 256 /\ ~(k = 0) /\
       (k = 83 \/ k = 84 \/ ps = []) /\
       ht_queued ctx k x y s /\ ht_saved_rule tys tms (LENGTH db) k x y ps r))`;;

let HT_STASH_WAIT = prove
 (`!ctx tys tms db ns pending ps s.
    ht_stash ctx (tys,tms,db,ns,pending) ps s ==>
    (read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 <=> pending = NONE) /\
    (pending = NONE ==> ps = [])`,
  REWRITE_TAC[ht_stash;ht_queued] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`;ARITH_RULE `0 < 2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_STASH_EXTEND = prove
 (`!ctx tys tms db ns pending ps s.
    ht_stash ctx (tys,tms,db,ns,pending) ps s ==>
    (!ty. ht_stash ctx (CONS ty tys,tms,db,ns,pending) ps s) /\
    (!tm. ht_stash ctx (tys,CONS tm tms,db,ns,pending) ps s)`,
  REWRITE_TAC[ht_stash] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN GEN_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`;`x:num`;`y:num`;`r:ht_rule`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SAVED_RULE_EXTEND]);;

let HT_ADVANCE_DECL = prove
 (`!k xs tys tms db ns pending st'.
    ht_declaration_opcode k /\
    ht_advance (CONS k xs) (tys,tms,db,ns,pending) = SOME st' ==>
    (?ty. st' = (CONS ty tys,tms,db,ns,pending)) \/
    (?tm. st' = (tys,CONS tm tms,db,ns,pending))`,
  REWRITE_TAC[ht_declaration_opcode] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[ht_advance;ht_kind;HD;ARITH_EQ;HT_BIND;option_INJ] THEN MESON_TAC[]);;

let HT_STASH_DECL = prove
 (`!k xs ctx st st' ps s.
    ht_declaration_opcode k /\ ht_advance (CONS k xs) st = SOME st' /\
    ht_stash ctx st ps s ==> ht_stash ctx st' ps s`,
  REPEAT GEN_TAC THEN SPEC_TAC(`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`,
                              `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_ADVANCE_DECL)
    (STRIP_ASSUME_TAC o MATCH_MP HT_STASH_EXTEND)) THEN ASM_REWRITE_TAC[]);;

let HT_STASH_MEMORY = prove
 (`!ctx st ps writes s t. ht_stash ctx st ps s /\
    ht_protected writes s t /\ ALL (nonoverlapping (word_add ctx (word 152),32)) writes
    ==> ht_stash ctx st ps t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP HT_PROTECTED_WORDS)) THEN
  REWRITE_TAC[ht_same_words] THEN
  DISCH_THEN(fun th -> MAP_EVERY (MP_TAC o C SPEC th) [`0`;`8`;`16`;`24`]) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ht_stash;ht_queued] THEN
  REPEAT(DISCH_THEN(fun th -> if is_eq(concl th) then REWRITE_TAC[th] else failwith "stash")) THEN
  REWRITE_TAC[]);;

let HT_QUEUE_COUNT = prove
 (`!stack ctx s t.
    nonoverlapping (ctx,184) (word_sub stack (word 64),72) /\
    ht_queue_effect stack ctx s t ==>
    read (memory :> bytes64 (word_add ctx (word 176))) t =
    read (memory :> bytes64 (word_add ctx (word 176))) s`,
  REWRITE_TAC[ht_queue_effect;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add ctx (word 176):int64`;`8`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let HT_FIXED_TAG_BOUND = prove
 (`!k unary. ht_fixed_tag k unary ==> k < 256 /\ ~(k = 0)`,
  REWRITE_TAC[ht_fixed_tag] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let HT_QUEUE_STASH = prove
 (`!ctx tys tms db ns pending ps s t stack k unary x y r args.
    ht_stash ctx (tys,tms,db,ns,pending) ps s /\
    read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
    ht_fixed_tag k unary /\
    nonoverlapping (ctx,184) (word_sub stack (word 64),72) /\
    ht_queue_effect stack ctx s t /\ ht_queued ctx k x y t /\
    ht_saved_rule tys tms (LENGTH db) k x y [] r /\
    ht_advance (CONS k args) (tys,tms,db,ns,NONE) = SOME(tys,tms,db,ns,SOME r)
    ==> ps = [] /\ ht_advance (CONS k args) (tys,tms,db,ns,pending) = SOME(tys,tms,db,ns,SOME r) /\
        ht_stash ctx (tys,tms,db,ns,SOME r) [] t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FIXED_TAG_BOUND) THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_STASH_WAIT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_stash;option_DISTINCT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[ht_stash];
    FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
      SUBST1_TAC(MATCH_MP HT_QUEUE_COUNT (CONJ th h)))) THEN ASM_MESON_TAC[ht_stash];
    MAP_EVERY EXISTS_TAC [`k:num`;`x:num`;`y:num`;`r:ht_rule`] THEN ASM_REWRITE_TAC[]]);;
