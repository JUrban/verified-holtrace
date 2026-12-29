(* Bridge the raw instruction contracts and the recursive comparison. *)
needs "../outer-proof/sdecode.ml";;

let ht_sm_args =
 [`pc:num`;`base:int64`;`masks:int64`;`nodes:num->ht_local->bool`;
  `named:num->term->bool`;`types:num->type->bool`;`p:int64`;`il:(term#term)list`;`w:int64`];;

let ht_sm_state_tac st =
  let h = REWRITE_RULE[ht_sm_state] (ASSUME st) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sm_reads] (MATCH_MP HT_SM_SITE site)) THEN
  MAP_EVERY ASSUME_TAC (tl(butlast(CONJUNCTS(REWRITE_RULE[ht_sm_site] site))));;

let ht_sm_rd_tac th =
  let rd,keep = CONJ_PAIR(MATCH_MP HT_SM_READ th) in
  ASSUME_TAC rd THEN ASSUME_TAC(SPECL [`w:int64`;`d:num`] keep);;

let ht_sm_resume_tac d r s =
  MATCH_MP_TAC HT_SM_RESUME THEN MAP_EVERY EXISTS_TAC [d;s;r] THEN ASM_REWRITE_TAC[];;

let ht_sm_once_spec =
 `!pc base masks nodes named types p il w a b l r d.
    nodes (val a) l /\ nodes (val b) r /\ d <= 393216 ==>
    ensures x86
      (\s. ht_sm_state pc base masks nodes named types p il w d s /\
           read RIP s = word(pc+16) /\ read R9 s = a /\ read R10 s = b)
      (\s. ht_sm_state pc base masks nodes named types p il w d s /\
           ht_sm_case pc nodes il l r d s)
      (ht_sm_keep w d)`;;

let HT_SM_ONCE = prove
 (ht_sm_once_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_sm_state_tac `ht_sm_state pc base masks nodes named types p il w d s` THEN
  let root i t = FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MP (SPECL [i;t] th) h))) in
  root `a:int64` `l:ht_local` THEN root `b:int64` `r:ht_local` THEN
  let x = `read (memory :> bytes64 (ht_key_addr base a)) s` in
  let y = `read (memory :> bytes64 (ht_key_addr base b)) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`base:int64`;`masks:int64`;`a:int64`;`b:int64`;x;y;
    `ht_proj_mask (ht_named_id named) l`;`ht_smask (ht_named_id named) il`;
    `word d:int64`;`read RBP s`] HT_SM_STEP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ht_sm_rd_tac o MATCH_MP HT_SM_SAVED)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ht_sm_resume_tac `d:num` `d:num` `s:x86state`;
    MATCH_MP_TAC (SPECL [`pc:num`;`nodes:num->ht_local->bool`;`named:num->term->bool`;
      `types:num->type->bool`;`il:(term#term)list`;`a:int64`;`b:int64`;`l:ht_local`;
      `r:ht_local`;x;y;`d:num`;`read RBP s`;`t:x86state`] HT_SM_DECODE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let HT_SM_ENTER = prove
 (`!pc base masks nodes named types p il w d x y. d < 393216 ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+144) /\
          read R9 s = x /\ read R10 s = y /\ read R11 s = x /\ read RAX s = y)
     (\s. ht_sm_state pc base masks nodes named types p il w (SUC d) s /\
          read RIP s = word(pc+16) /\ read R9 s = ht_lo31 x /\ read R10 s = ht_lo31 y /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack 0 (val(ht_hi31 x)) (val(ht_hi31 y)))
     (ht_sm_keep w d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_sm_state_tac `ht_sm_state pc base masks nodes named types p il w d s` THEN
  let site = ASSUME `ht_sm_site pc base masks nodes named types p il w s` in
  let depth = ASSUME `d < 393216` in
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`w:int64`;`d:num`;`x:int64`;`y:int64`] HT_SM_PUSH)
      (CONJ depth (MATCH_MP HT_SM_ADDR (CONJ site depth)))) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(MATCH_MP HT_SM_PUSH_KEEP (CONJ depth h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  ht_sm_resume_tac `d:num` `d:num` `s:x86state`);;

let HT_SM_LEAVE = prove
 (`!pc base masks nodes named types p il w d x y. d < 393216 ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w (SUC d) s /\
          read RIP s = word(pc+214) /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack 0 (val(ht_hi31 x)) (val(ht_hi31 y)))
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+16) /\ read R9 s = ht_hi31 x /\ read R10 s = ht_hi31 y)
     (ht_sm_keep w d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_sm_state_tac `ht_sm_state pc base masks nodes named types p il w (SUC d) s` THEN
  MP_TAC(SPECL [`pc:num`;`w:int64`;`d:num`;`ht_hi31 x`;`ht_hi31 y`] HT_SM_POP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_hi31;HT_LO31] THEN ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC(SPECL [`w:int64`;`d:num`] (MATCH_MP HT_SM_POP_KEEP h)))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  ht_sm_resume_tac `SUC d` `d:num` `s:x86state`);;

let ht_sm_finish = new_definition
 `ht_sm_finish pc base masks nodes named types p il w l r d s <=>
    read RIP s = word(pc+245) \/
    read RIP s = word(pc+214) /\ ht_sm_state pc base masks nodes named types p il w d s /\
    ht_lreplace (ht_simage il) l = r`;;

let ht_sm_equal_spec =
 `!pc base masks nodes named types p il w d a b l r.
    nodes (val a) (ht_lreplace (ht_simage il) l) /\ nodes (val b) r ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+209) /\ read R9 s = a /\ read R10 s = b)
     (ht_sm_finish pc base masks nodes named types p il w l r d)
     (ht_sm_keep w d)`;;

let ht_sm_leaf_spec =
 `!pc base masks nodes named types p il w d a b v r.
    nodes (val a) (HLeaf(HFree v)) /\ nodes (val b) r ==>
    ensures x86
     (\s. ht_sm_state pc base masks nodes named types p il w d s /\
          read RIP s = word(pc+180) /\ read R9 s = a /\ read R10 s = b)
     (ht_sm_finish pc base masks nodes named types p il w (HLeaf(HFree v)) r d)
     (ht_sm_keep w d)`;;

let HT_SM_EQUAL = prove
 (ht_sm_equal_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_sm_state_tac `ht_sm_state pc base masks nodes named types p il w d s` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`] HT_SM_SAME) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_sm_rd_tac o MATCH_MP HT_SM_SAVED)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_sm_finish] THEN DISJ2_TAC THEN CONJ_TAC THENL
   [ht_sm_resume_tac `d:num` `d:num` `s:x86state`;ASM_MESON_TAC[ht_codes]]);;

let HT_SM_LEAF = prove
 (ht_sm_leaf_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_sm_state_tac `ht_sm_state pc base masks nodes named types p il w d s` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`word(LENGTH(il:(term#term)list)):int64`;
    `a:int64`;`b:int64`] HT_SM_INIT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC(MATCH_MP HT_SM_SAVED th))) THEN
  MP_TAC(SPECL [`il:(term#term)list`;`pc:num`;`nodes:num->ht_local->bool`;
      `read memory s`;`p:int64`;`a:int64`;`b:int64`;`v:term`] HT_SM_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_smatch_mc` THEN
    UNDISCH_TAC `ht_sm_saved s u` THEN REWRITE_TAC[ht_sm_saved] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  ht_sm_rd_tac (MATCH_MP HT_SM_COMPOSE
    (CONJ (ASSUME `ht_sm_saved s u`) (ASSUME `ht_sm_saved u t`))) THEN
  MP_TAC(SPECL (ht_sm_args @ [`d:num`;`read R9 t`;`b:int64`;
      `HLeaf(HFree v)`;`r:ht_local`]) HT_SM_EQUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_lreplace;ht_lreplace_ref];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ht_sm_resume_tac `d:num` `d:num` `s:x86state`;ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
