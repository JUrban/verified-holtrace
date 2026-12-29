(* The instruction dispatch has four possible continuations. A term
   may be discarded, replaced with the body of an abstraction, split
   into two obligations, or rejected. *)
needs "../outer-proof/visit_frame.ml";;

let ht_visit_case = new_definition
 `ht_visit_case pc nodes v a d s <=>
    read RIP s = word(pc+137) \/
    read RIP s = word(pc+123) /\ ~VFREE_IN v a \/
    read RIP s = word(pc+36) /\ (?x ty t. a = Abs x ty t /\ nodes (val(read RAX s)) t) \/
    read RIP s = word(pc+114) /\ d < 393216 /\
       ?l r. a = Comb l r /\ nodes (val(read R9 s)) l /\ nodes (val(read RAX s)) r`;;

let ht_visit_decode_spec =
 `!pc nodes ns tys i b a v k d fuel s.
    ht_codes nodes /\ nodes (val (i:int64)) a /\ nodes (val b) v /\
    (?x ty. v = Var x ty) /\ ht_key ns tys nodes k a /\ d <= 393216 /\
    (if fuel:int64 = word 0 \/ i = b then read RIP s = word(pc+137)
     else if val(word_ushr k 62) < 2 then read RIP s = word(pc+123)
     else if word_ushr k 62 = word 2 then
          if val (word d:int64) < 393216 then read RIP s = word(pc+114) /\
            read RAX s = ht_lo31 k /\ read R9 s = ht_hi31 k
          else read RIP s = word(pc+137)
     else if ht_hi31 k = b then read RIP s = word(pc+123)
     else read RIP s = word(pc+36) /\ read RAX s = ht_lo31 k)
     ==> ht_visit_case pc nodes v a d s`;;

let HT_VISIT_DECODE = prove
 (ht_visit_decode_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_visit_case] THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
    | [codes;node;binder;var;key;bound;result] ->
        let eq = MATCH_MP HT_VISIT_ID (CONJ codes (CONJ node binder)) in
        MAP_EVERY ASSUME_TAC [codes;binder;bound] THEN STRIP_ASSUME_TAC var THEN
        MP_TAC (REWRITE_RULE[eq] result) THEN
        MP_TAC (CONJUNCT1(MATCH_MP HT_KEY_FIELDS key))
    | _ -> failwith "visit") THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[prove(`!k:int64. k = word 2 <=> val k = 2`,
     REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV)] THEN
  STRUCT_CASES_TAC (SPEC `a:term` (cases "term")) THEN REWRITE_TAC[ht_shape] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH;VFREE_IN;term_INJ;term_DISTINCT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ht_codes;term_INJ]);;

let ht_visit_state = new_definition
 `ht_visit_state pc base nodes work b d s <=>
    ht_visit_site pc base nodes work s /\ read RDX s = base /\ read R11 s = b /\
    read R14 s = word d /\ read R15 s = work`;;

let HT_VISIT_RESUME = prove
 (`!pc base nodes work b d s t j r.
    ht_visit_state pc base nodes work b d s /\ ht_visit_keep work r s t /\
    read R14 t = word j ==> ht_visit_state pc base nodes work b j t`,
  REWRITE_TAC[ht_visit_state;ht_visit_keep;ht_visit_regs] THEN
  MESON_TAC[HT_VISIT_ADVANCE]);;

let ht_visit_once_spec =
 `!pc base nodes work i b a v d.
    nodes (val i) a /\ nodes (val b) v /\ (?x ty. v = Var x ty) /\ d <= 393216 ==>
    ensures x86
      (\s. ht_visit_state pc base nodes work b d s /\
           read RIP s = word(pc+36) /\ read RAX s = i)
      (\s. ht_visit_state pc base nodes work b d s /\ ht_visit_case pc nodes v a d s)
      (ht_visit_keep work d)`;;

let HT_VISIT_ONCE = prove
 (ht_visit_once_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_state] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_visit_state`)) THEN
  FIRST_ASSUM (fun th ->
    let site = MATCH_MP HT_VISIT_SITE th in
    ASSUME_TAC (CONJUNCT1 site) THEN
    ASSUME_TAC (el 1 (CONJUNCTS (REWRITE_RULE[ht_visit_site] th))) THEN
    let h = ASSUME `(nodes:num->term->bool) (val (i:int64)) a` in
      STRIP_ASSUME_TAC (MATCH_MP (SPECL [`i:int64`;`a:term`] (CONJUNCT2 site)) h)) THEN
  let key = `read (memory :> bytes64 (ht_key_addr base i)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`base:int64`;`i:int64`;`b:int64`;key;`word d:int64`;
                      `read RBP s`] HT_VISIT_STEP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun h ->
    let rd,keep = CONJ_PAIR(MATCH_MP HT_VISIT_RO h) in
    ASSUME_TAC rd THEN ASSUME_TAC(SPECL [`work:int64`;`d:num`] keep))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_VISIT_RESUME THEN
    MAP_EVERY EXISTS_TAC [`d:num`;`s:x86state`;`d:num`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPECL [`pc:num`;`nodes:num->term->bool`;`ns:num->string->bool`;
      `tys:num->type->bool`;`i:int64`;`b:int64`;`a:term`;`v:term`;key;`d:num`;
      `read RBP s`;`t:x86state`] HT_VISIT_DECODE) THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]]);;

let HT_VISIT_ENTER = prove
 (`!pc base nodes work b d x y. d < 393216 ==>
    ensures x86
     (\s. ht_visit_state pc base nodes work b d s /\ read RIP s = word(pc+114) /\
          read R9 s = x /\ read RAX s = y)
     (\s. ht_visit_state pc base nodes work b (SUC d) s /\ read RIP s = word(pc+36) /\
          read RAX s = y /\ read (memory :> bytes64 (ht_cell work d)) s = x)
     (ht_visit_keep work d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let st = ASSUME `ht_visit_state pc base nodes work b d s` in
  let site = CONJUNCT1(REWRITE_RULE[ht_visit_state] st) in
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_visit_state] st) THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP HT_VISIT_SITE site)) THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`work:int64`;`d:num`;`x:int64`] HT_VISIT_PUSH)
     (CONJ (ASSUME `d < 393216`) (MATCH_MP HT_VISIT_ADDR (CONJ site (ASSUME `d < 393216`))))) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_VISIT_PUSH_KEEP (CONJ (ASSUME `d < 393216`) h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_RESUME THEN
  MAP_EVERY EXISTS_TAC [`d:num`;`s:x86state`;`d:num`] THEN ASM_REWRITE_TAC[]);;

let HT_VISIT_LEAVE = prove
 (`!pc base nodes work b d x. d < 393216 ==>
    ensures x86
     (\s. ht_visit_state pc base nodes work b (SUC d) s /\ read RIP s = word(pc+123) /\
          read (memory :> bytes64 (ht_cell work d)) s = x)
     (\s. ht_visit_state pc base nodes work b d s /\ read RIP s = word(pc+36) /\ read RAX s = x)
     (ht_visit_keep work d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let st = ASSUME `ht_visit_state pc base nodes work b (SUC d) s` in
  let site = CONJUNCT1(REWRITE_RULE[ht_visit_state] st) in
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_visit_state] st) THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP HT_VISIT_SITE site)) THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`work:int64`;`d:num`;`x:int64`] HT_VISIT_POP)
      (ASSUME `d < 393216`)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(SPECL [`work:int64`;`d:num`] (MATCH_MP HT_VISIT_POP_KEEP h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_RESUME THEN
  MAP_EVERY EXISTS_TAC [`SUC d`;`s:x86state`;`d:num`] THEN ASM_REWRITE_TAC[]);;

let ht_visit_contract = new_definition
 `ht_visit_contract pc base nodes work b v a <=>
    !i d. nodes (val i) a /\ d <= 393216 ==>
    ensures x86
      (\s. ht_visit_state pc base nodes work b d s /\
           read RIP s = word(pc+36) /\ read RAX s = i)
      (\s. read RIP s = word(pc+137) \/
           read RIP s = word(pc+123) /\ ht_visit_state pc base nodes work b d s /\
           ~VFREE_IN v a)
      (ht_visit_keep work d)`;;

let ht_visit_pair_spec =
 `!pc base nodes work b v l r d x y.
    ht_visit_contract pc base nodes work b v l /\
    ht_visit_contract pc base nodes work b v r /\
    nodes (val x) l /\ nodes (val y) r /\ d < 393216 ==>
    ensures x86
      (\s. ht_visit_state pc base nodes work b d s /\ read RIP s = word(pc+114) /\
           read R9 s = x /\ read RAX s = y)
      (\s. read RIP s = word(pc+137) \/
           read RIP s = word(pc+123) /\ ht_visit_state pc base nodes work b d s /\
           ~VFREE_IN v (Comb l r))
      (ht_visit_keep work d)`;;

let HT_VISIT_PAIR = prove
 (ht_visit_pair_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_visit_contract] THEN
  GEN_REWRITE_TAC RAND_CONV [ensures] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let enter = [`pc:num`;`base:int64`;`nodes:num->term->bool`;`work:int64`;`b:int64`;`d:num`;`x:int64`] in
  let depth = ASSUME `d < 393216` in
  HT_CHAIN_TAC(MATCH_MP (SPECL (enter @ [`y:int64`]) HT_VISIT_ENTER) depth) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  USE_THEN "right" (fun th -> MP_TAC(SPECL [`y:int64`;`SUC d`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
    [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out")
     (STRIP_ASSUME_TAC o MATCH_MP HT_VISIT_WEAK)) THEN
  let join u v w = ASSUME_TAC(MATCH_MP HT_VISIT_JOIN
     (CONJ (ASSUME (list_mk_comb(`ht_visit_keep`,[`work:int64`;`d:num`;u;v])))
           (ASSUME (list_mk_comb(`ht_visit_keep`,[`work:int64`;`d:num`;v;w]))))) in
  join `s:x86state` `t:x86state` `u:x86state` THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL enter HT_VISIT_LEAVE) depth) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
  join `s:x86state` `u:x86state` `w:x86state` THEN
  USE_THEN "left" (fun th -> MP_TAC(SPECL [`x:int64`;`d:num`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out") ASSUME_TAC) THEN
  join `s:x86state` `w:x86state` `z:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REMOVE_THEN "out" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[VFREE_IN]);;

let ht_visit_tree_spec =
 `!pc base nodes work b v.
    nodes (val b) v /\ (?x ty. v = Var x ty) ==>
    !a. ht_visit_contract pc base nodes work b v a`;;

let HT_VISIT_TREE = prove
 (ht_visit_tree_spec,
  (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  let one a =
    GEN_REWRITE_TAC I [ht_visit_contract] THEN
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [ensures] THEN BETA_TAC THEN
    DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`;`base:int64`;`nodes:num->term->bool`;`work:int64`;
       `i:int64`;`b:int64`;a;`v:term`;`d:num`] HT_VISIT_ONCE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN
    REWRITE_TAC[ht_visit_case;term_INJ;term_DISTINCT;UNWIND_THM1;UNWIND_THM2] THEN
    STRIP_TAC THEN TRY (MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN NO_TAC) in
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:string`;`ty:type`] THEN one `Var n ty`;
    X_GEN_TAC `ty:type` THEN one `Equal ty`;
    X_GEN_TAC `ty:type` THEN one `Select ty`;
    MAP_EVERY X_GEN_TAC [`l:term`;`r:term`] THEN STRIP_TAC THEN one `Comb l r`;
    MAP_EVERY X_GEN_TAC [`n:string`;`ty:type`;`a:term`] THEN DISCH_TAC THEN one `Abs n ty a`])
   THENL
   [MP_TAC(SPECL [`pc:num`;`base:int64`;`nodes:num->term->bool`;`work:int64`;`b:int64`;
       `v:term`;`l:term`;`r:term`;`d:num`;`read R9 t`;`read RAX t`] HT_VISIT_PAIR);
    FIRST_ASSUM (fun h -> MP_TAC(SPECL [`read RAX t`;`d:num`]
      (REWRITE_RULE[ht_visit_contract] h)))] THEN
  ((ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC]) THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "child") ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  (CONJ_TAC THENL
   [REMOVE_THEN "child" MP_TAC THEN REWRITE_TAC[VFREE_IN] THEN MESON_TAC[];
    MATCH_MP_TAC HT_VISIT_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]])));;
