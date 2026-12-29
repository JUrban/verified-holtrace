(* The successful bijection branch bypasses the definition table check.
   Its evidence must therefore suffice for any successful qualified read. *)
needs "../../proof/typed_cgraph.ml";;

let ht_tc_scratch = new_definition
 `ht_tc_scratch stack =
    [(word_sub stack (word 24),24);(ht_visit_area (word_sub stack (word 24)),3145728)]`;;

let ht_tc_room = new_definition
 `ht_tc_room pc stack layout a bs rs <=>
    let ctx = FST layout in
    ht_space layout /\
    ALL (nonoverlapping (word_sub stack (word 24),24)) (ht_regions layout) /\
    ALL (nonoverlapping (ht_visit_area (word_sub stack (word 24)),3145728)) (ht_regions layout) /\
    ALLPAIRS nonoverlapping
      [(word pc,3928);(word(pc+3928),396);(word_add ctx (word 32),8);
       (word_add ctx (word 464),8);(word_add ctx (word 480),8);(a,LENGTH(bs:byte list))]
      (ht_tc_scratch stack) /\
    ALLPAIRS nonoverlapping rs (ht_tc_scratch stack)`;;

let HT_TC_CLEAR = prove
 (`!pc stack layout a bs rs pre ys.
    ht_tc_room pc stack layout a bs rs /\ bs = APPEND pre ys ==>
    ht_bu_clear (pc+3928) (FST layout) (word_sub stack (word 24)) rs
       (word_sub (word_add a (word(LENGTH bs))) (word(LENGTH ys))) ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tc_room;LET_DEF;LET_END_DEF;ht_bu_clear;
    ht_tc_scratch;ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP HT_CURSOR_SUB
    (CONJ (REWRITE_RULE[ASSUME `bs = APPEND pre (ys:byte list)`;LENGTH_APPEND] h)
     (SPEC `LENGTH(pre:byte list) + LENGTH(ys:byte list)` LE_REFL)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;WORD_ADD;WORD_ADD_ASSOC;ALL;
    WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
  REWRITE_TAC[GSYM ALLPAIRS_MEM;MEM] THEN RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALLPAIRS_MEM;MEM]) THEN ASM_MESON_TAC[]);;

let HT_TC_KEEP = prove
 (`!stack s t u v.
    ht_protected [(word_sub stack (word 24),24)] s t /\
    ht_protected [(ht_visit_area (word_sub stack (word 24)),3145728)] t u /\
    ht_protected [(word_sub stack (word 8),8)] u v ==>
    ht_protected (ht_tc_scratch stack) s v`,
  REWRITE_TAC[ht_protected;ht_tc_scratch;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN TRANS_TAC EQ_TRANS `read (memory :> bytes(a,n)) u` THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;ASM_SIMP_TAC[]]);;

let ht_tc_direct = new_definition
 `ht_tc_direct pc stack a bs ds tys tms s <=>
    read RIP s = word(pc+1328) /\ read RSP s = stack /\ read R14 s = word 99 /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    (!tm. ht_read_qualified (word 99) tys tms (MAP val (bs:byte list)) = SOME tm ==>
          ht_td_constant ds tys tms (MAP val bs) tm)`;;

let ht_tc_data = new_definition
 `ht_tc_data pc layout a bs rs prior old ds tys tms q s <=>
    bytes_loaded s (word pc) ht_tc_code /\ bytes_loaded s (word(pc+3928)) ht_bijuse_mc /\
    ht_known prior old layout tys tms s /\ ht_input s a bs /\
    read (memory :> bytes64 (word_add (FST layout) (word 480))) s = q /\
    read (memory :> bytes64 (word_add (FST layout) (word 464))) s = word(LENGTH(ht_operators ds)) /\
    ht_bij_store rs prior tms q (FILTER ht_subset_entry ds) s`;;

let HT_TC_KNOWN = prove
 (`!prior old layout tys tms a n s t.
    ht_known prior old layout tys tms s /\
    ht_protected [(a,n)] s t /\ ALL (nonoverlapping (a,n)) (ht_regions layout) ==>
    ht_known prior old layout tys tms t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known] THEN
  MAP_EVERY X_GEN_TAC ([`prior:num->type->bool`;`old:num->term->bool`] @
    striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  MP_TAC(ISPEC ht_layout_tm HT_SG_STABLE) THEN
  REWRITE_TAC[ht_sg_stores] THEN ASM_MESON_TAC[]);;

let HT_TC_DATA = prove
 (`!pc stack layout a bs rs prior old ds tys tms q s t.
    ht_tc_room pc stack layout a bs rs /\
    ht_tc_data pc layout a bs rs prior old ds tys tms q s /\
    ht_protected [(word_sub stack (word 24),24)] s t ==>
    ht_tc_data pc layout a bs rs prior old ds tys tms q t`,
  REWRITE_TAC[ht_tc_room;LET_DEF;LET_END_DEF;ht_tc_data;ht_tc_scratch;ALLPAIRS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_TC_KNOWN THEN MAP_EVERY EXISTS_TAC [`word_sub stack (word 24):int64`;`24`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
  MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;fst HT_TC_EXEC;fst HT_BIJUSE_EXEC;HT_BIJ_FOOTPRINT] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALLPAIRS_MEM;MEM]) THEN
  REWRITE_TAC[GSYM ALLPAIRS_MEM;MEM] THEN ASM_MESON_TAC[]);;

let ht_tc_use_spec =
 `!pc stack layout a bs rs prior old ds tys tms q i ys.
    ht_tc_room pc stack layout a bs rs /\ LENGTH bs < 2 EXP 64 /\ LENGTH tys < 2 EXP 64 /\
    2 * LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64 /\
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys /\
    ht_decode_slot (LENGTH tys) (MAP val bs) = SOME(i,MAP val (ys:byte list)) /\
    (?pre. bs = APPEND pre ys) ==>
    ensures x86
     (\s. ht_tc_data pc layout a bs rs prior old ds tys tms q s /\
          read RIP s = word(pc+3882) /\ read RSP s = stack /\ read RBX s = FST layout /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read RAX s = word i /\ read RDX s = word(LENGTH ys))
     (\s. ht_oq_selected pc stack (FST layout) a (word(LENGTH bs)) s \/
          ht_tc_direct pc stack a bs ds tys tms s)
     (\s t. ht_claim_regs s t /\ ht_protected (ht_tc_scratch stack) s t)`;;

let ht_tc_room_facts = REWRITE_RULE[ht_tc_room;LET_DEF;LET_END_DEF;ht_tc_scratch;ALLPAIRS;ALL];;

let HT_TC_USE = prove
 (ht_tc_use_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(ht_tc_room_facts (CONJUNCT1 h)) THEN STRIP_ASSUME_TAC h) THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `bs:byte list`
    then LABEL_TAC "suffix" h else failwith "suffix") THEN
  USE_THEN "suffix" (fun h ->
    MP_TAC (AP_TERM `LENGTH:byte list->num` h) THEN
    FIRST_ASSUM (fun r -> ASSUME_TAC(MATCH_MP HT_TC_CLEAR (CONJ r h)))) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ty:type` ASSUME_TAC o MATCH_MP HT_ABS_SLOT_EXISTS o
    GEN_REWRITE_RULE I [HT_DECODE_SLOT]) THEN
  SUBGOAL_THEN `ht_type_ok (ht_arity ds) ty /\ i < 2 EXP 64 /\ LENGTH(ys:byte list) < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ht_slot tys i (ty:type)` THEN REWRITE_TAC[ht_slot] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[GSYM ALL_EL;ARITH_RULE `i<n ==> n-1-i<n`];
      ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_tc_data] (CONJUNCT1 h)) THEN STRIP_ASSUME_TAC h) THEN
  MP_TAC(SPEC_ALL HT_TC_SLOT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let ctx = mk_icomb(`FST:A#B->A`,layout)
  and sp = `word_sub stack (word 24):int64` in
  MP_TAC(INST [ctx,`ctx:int64`;`word(LENGTH(bs:byte list)):int64`,`n:int64`;
    `word(LENGTH(ys:byte list)):int64`,`z:int64`] (SPEC_ALL HT_TC_PUSH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TC_PUSH_KEEP)) THEN
  MP_TAC(SPEC_ALL HT_TC_DATA) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tc_data])] THEN
  MP_TAC(INST [`pc+3928`,`pc:num`;sp,`stack:int64`;ctx,`ctx:int64`;`word(pc+3906):int64`,`ra:int64`;
      `t:x86state`,`s:x86state`] (SPEC_ALL HT_TC_LIVE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SG_STABLE THEN
    MAP_EVERY EXISTS_TAC [sp;`24`;`s:x86state`] THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let addr = `word_sub (word_add a (word(LENGTH(bs:byte list)))) (word(LENGTH(ys:byte list))):int64` in
  MP_TAC(INST [`pc+3928`,`pc:num`;sp,`stack:int64`;ctx,`ctx:int64`;`word(pc+3906):int64`,`ra:int64`;
     addr,`a:int64`;`ys:byte list`,`xs:byte list`] (SPEC_ALL HT_BIJUSE_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [REWRITE_TAC[] THEN SUBGOAL_THEN `ht_input t (word_sub (word_add a (word(LENGTH(bs:byte list)))) (word(LENGTH(ys:byte list)))) ys` ASSUME_TAC THENL
     [USE_THEN "suffix" (fun h -> FIRST_ASSUM (fun d ->
       ACCEPT_TAC(MATCH_MP HT_ON_TAIL (CONJ h d))));ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_post;ht_claim_regs])) THEN
  MP_TAC(INST [`word(LENGTH(bs:byte list)):int64`,`n:int64`;`read RAX u`,`z:int64`]
    (SPEC_ALL HT_TC_POP)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub (s:int64) (word 24)) (word 8) = word_sub s (word 16)`] THEN
    REPEAT CONJ_TAC THENL [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME] THEN
    MAP_EVERY EXISTS_TAC [`[(ht_visit_area (word_sub stack (word 24)),3145728)]`;`t:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_TC_EXEC] THEN REWRITE_TAC[ht_visit_area] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TC_POP_KEEP)) THEN
  ht_og_now THEN REWRITE_TAC[ht_claim_regs] THEN CONJ_TAC THENL
   [ALL_TAC;ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TC_KEEP THEN
    MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM (MP_TAC o check (is_cond o concl)) THEN COND_CASES_TAC THENL
   [STRIP_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[ht_oq_selected];DISCH_TAC] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[ht_tc_direct] THEN MATCH_MP_TAC HT_TC_SUFFIX THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`ys:byte list`;`ty:type`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
