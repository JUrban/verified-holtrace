(* The remaining proof obligation for each binary instruction is confined
   to the two parent conclusions and the new claimed conclusion. *)
needs "../outer-proof/sets.ml";;

let ht_binary_tag = new_definition
 `ht_binary_tag k <=> k = 69 \/ k = 80 \/ k = 86 \/ k = 90`;;

let ht_binary_rule = new_definition
 `ht_binary_rule k i j =
   if k = 69 then HComb i j else if k = 80 then HEqmp i j
   else if k = 86 then HTrans i j else HDeduct i j`;;

let ht_concludes = new_definition
 `ht_concludes k a b p <=>
    ht_wt p /\ typeof p = Bool /\
    (if k = 69 then
       ?f g x y. a = (f === g) /\ b = (x === y) /\ ht_wt (Comb f x) /\
          ht_localize p [] = ht_image_eq (codomain (typeof f))
            (HApp (ht_localize f []) (ht_localize x []))
            (HApp (ht_localize g []) (ht_localize y []))
     else if k = 80 then
       ?l r. a = (l === r) /\ ht_localize l [] = ht_localize b [] /\
             ht_localize p [] = ht_localize r []
     else if k = 86 then
       ?l u v r. a = (l === u) /\ b = (v === r) /\ ht_localize u [] = ht_localize v [] /\
          ht_localize p [] = ht_image_eq (typeof l) (ht_localize l []) (ht_localize r [])
     else ht_localize p [] = ht_image_eq (typeof a) (ht_localize a []) (ht_localize b []))`;;

let HT_BINARY_SAVED = prove
 (`!k tys tms n x y rule. ht_binary_tag k /\ ht_saved_rule tys tms n k x y [] rule
      ==> x < n /\ y < n /\ rule = ht_binary_rule k (n-1-x) (n-1-y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_binary_tag] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_saved_rule;ht_distance;ht_binary_rule;ARITH_EQ] THEN MESON_TAC[]);;

let HT_BINARY_PARENT = prove
 (`!db i. i < LENGTH(db:(term list#term)list) ==>
     ?a p. ht_slot db i (a,p) /\ ht_get db (LENGTH db-1-i) a p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_slot;ht_get] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(db:(term list#term)list)-1-i < LENGTH db` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN MESON_TAC[PAIR]]);;

let ht_binary_direct_spec =
 `!k db x y a b left right h p.
    ht_binary_tag k /\ ht_get db x a left /\ ht_get db y b right /\
    ht_concludes k left right p /\
    ht_emit_claim h p
      (if word k:int64 = word 90 then (ht_image a DELETE ht_localize right []) UNION
                                      (ht_image b DELETE ht_localize left [])
       else ht_image a UNION ht_image b) (ht_localize p [])
    ==> ht_direct (ht_binary_rule k x y) db h p`;;

let HT_BINARY_DIRECT = prove
 (ht_binary_direct_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_binary_tag] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_concludes;ht_binary_rule;ht_direct;ARITH_EQ] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:term list`;`b:term list`;`f:term`;`g:term`;`x':term`;`y':term`];
    MAP_EVERY EXISTS_TAC [`r:term`;`a:term list`;`b:term list`;`l:term`;`right:term`];
    MAP_EVERY EXISTS_TAC [`a:term list`;`b:term list`;`l:term`;`u:term`;`v:term`;`r:term`];
    MAP_EVERY EXISTS_TAC [`a:term list`;`b:term list`;`left:term`;`right:term`]] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_emit_claim]) THEN ASM_MESON_TAC[ht_emit_claim]);;

let ht_conclusion_slot = new_definition
 `ht_conclusion_slot cells ends slots types nodes m i v t <=>
    read (bytes64 (ht_cell ends (SUC i))) m = word(v+1) /\ v < 2 EXP 61 /\
    ht_reference types nodes t (ht_flat_slot slots (ht_cell cells v) m)`;;

let HT_RANGE_CONCLUSION = prove
 (`!cells ends slots cache tb types nodes m f g i h p u v.
    ht_range cells ends slots cache tb types nodes m f g i h p u v
    ==> ht_conclusion_slot cells ends slots types nodes m i v p`,
  REWRITE_TAC[ht_range;ht_conclusion_slot] THEN MESON_TAC[]);;

let ht_binary_head = new_definition
 `ht_binary_head code k <=>
   !pc stack ctx ra slots cache cells ends nb tb mb names types nodes m f g i j n
       left right p va vb v.
    i < 2 EXP 64 /\ j < 2 EXP 64 /\ n < 2 EXP 64 /\
    ht_conclusion_slot cells ends slots types nodes m i va left /\
    ht_conclusion_slot cells ends slots types nodes m j vb right /\
    ht_conclusion_slot cells ends slots types nodes m n v p /\
    ht_encoded nodes cache m f g ==>
    ensures x86
     (\s. bytes_loaded s (word pc) code /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read memory s = m /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          ht_queued ctx k i j s /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc + LENGTH code) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_concludes k left right p)
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let ht_binary_validator_spec =
 `!code k. ht_binary_tag k /\ ht_binary_head code k ==>
     ht_cached_validator (APPEND code ht_sets_mc) k`;;

let HT_BINARY_VALIDATOR = prove
 (ht_binary_validator_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_binary_head] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "head")) THEN
  REWRITE_TAC[ht_cached_validator;ht_indexed_view;ht_proof_store;LENGTH;ensures;
              bytes_loaded_append] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`;`tys:type list`;`tms:term list`;
   `LENGTH(db:(term list#term)list)`;`left:num`;`right:num`;`r:ht_rule`] HT_BINARY_SAVED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:int64`;`nodes:num->term->bool`;`s:x86state`] HT_ENCODED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let db = `db:(term list#term)list` and n = `LENGTH(db:(term list#term)list)` in
  let parent i a p = MP_TAC(SPECL [db;i] HT_BINARY_PARENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN a (X_CHOOSE_THEN p STRIP_ASSUME_TAC))] in
  parent `left:num` `a:term list` `x:term` THEN parent `right:num` `b:term list` `y:term` THEN
  let range i a p u v =
    MP_TAC(SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
      `CONS (h,p) (db:(term list#term)list)`;`s:x86state`;`slots:int64`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ws:int64 list`;i;a;p;`nb:int64`;`tb:int64`;`mb:int64`;
      `names:num->string->bool`;`cache:int64`;`f:ht_local->int64`;`g:int64->ht_local`] HT_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SLOT_CONS] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN u (X_CHOOSE_THEN v (fun th ->
        ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP HT_RANGE_CONCLUSION th))))] in
  range `left:num` `a:term list` `x:term` `ua:num` `va:num` THEN
  range `right:num` `b:term list` `y:term` `ub:num` `vb:num` THEN
  range n `h:term list` `p:term` `u:num` `v:num` THEN
  let common = [`slots:int64`;`cache:int64`;`cells:int64`;`ends:int64`]
  and graph = [`types:num->type->bool`;`nodes:num->term->bool`;`read memory s`;
    `f:ht_local->int64`;`g:int64->ht_local`;`left:num`;`right:num`;n] in
  REMOVE_THEN "head" (MP_TAC o SPECL ([`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`] @
     common @ [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`] @ graph @
     [`x:term`;`y:term`;`p:term`;`va:num`;`vb:num`;`v:num`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (DISJ_CASES_THEN STRIP_ASSUME_TAC) (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if fst(strip_comb(concl th)) = `ht_concludes` then
     let h = REWRITE_RULE[ht_concludes] th in
     ASSUME_TAC(CONJUNCT1 h) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 h))
    else failwith "conclusion") THEN
  MP_TAC(SPECL ([`pc+LENGTH(code:byte list)`;`stack:int64`;`ctx:int64`;`ra:int64`] @
    common @ [`tb:int64`] @ graph @ [`a:term list`;`b:term list`;`h:term list`;
    `x:term`;`y:term`;`p:term`;`ht_localize p []`;`ua:num`;`va:num`;`ub:num`;`vb:num`;
    `u:num`;`v:num`;`word k:int64`]) HT_SETS_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_queued;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_BINARY_DIRECT THEN
  MAP_EVERY EXISTS_TAC [`a:term list`;`b:term list`;`x:term`;`y:term`] THEN ASM_REWRITE_TAC[]);;
