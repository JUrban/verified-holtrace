(* Recover the symbol key from the very equation compared at C.
   The R14 slot is restored by the match caller. *)
needs "../outer-proof/opaque_theorem.ml";;
needs "../../proof/flex_body.ml";;

let ht_ou_call_spec =
 `!pc stack ctx slots i packed.
    nonoverlapping (word pc,3578) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+523) /\ read RSP s = stack /\ read RBX s = ctx /\ read R14 s = i /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = packed)
     (\s. read RIP s = word(pc+304) /\ read RSP s = word_sub stack (word 8) /\
          read RAX s = packed /\ read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+536))
     (ht_od_call_frame stack)`;;

let HT_OU_CALL = prove
 (ht_ou_call_spec,
  REWRITE_TAC[ht_cell;ht_od_call_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2;3] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OU_SMALL = prove
 (`!stack s t. ht_visit_post stack s t ==> ht_oc_saved stack s t`,
  REWRITE_TAC[ht_visit_post;ht_oc_saved;ht_protected;ht_visit_area;ht_oc_area;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let ht_ou_data = new_definition
 `ht_ou_data pc stack ra ctx symbols nc env tms names types nodes pin leftn s <=>
    bytes_loaded s (word pc) ht_opaquegate_mc /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(SUC leftn) /\
    ht_od_table symbols nc env tms s /\ ht_od_graph ctx names types nodes s /\
    (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i s) 32)) x)`;;

let ht_ou_live = new_definition
 `ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s <=>
    read RBX s = ctx /\ LENGTH tms < 2 EXP 64 /\ nc < 2 EXP 31 /\
    (!j name. names j name ==> j <= nc) /\
    nonoverlapping (ctx,408) (symbols,8*SUC nc) /\
    ALLPAIRS nonoverlapping [(ctx,408);(symbols,8*SUC nc)] [(word pc,3578);(stack,8)] /\
    nonoverlapping (word pc,3578) (word_sub stack (word 8),8) /\
    (!t. ht_protected [(ht_oc_area stack,3146120)] s t ==>
      ht_ou_data pc stack ra ctx symbols nc env tms names types nodes pin leftn t)`;;

let HT_OU_READ = prove
 (`!pc stack ra ctx symbols nc env tms names types nodes pin leftn s.
    ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s ==>
    ht_ou_data pc stack ra ctx symbols nc env tms names types nodes pin leftn s`,
  REWRITE_TAC[ht_ou_live] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[ht_protected]);;

let HT_OU_ADVANCE = prove
 (`!pc stack ra ctx symbols nc env tms names types nodes pin leftn s t.
    ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
    ht_oc_saved stack s t ==>
    ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ou_live;ht_oc_saved;ht_claim_regs] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let ht_ou_args = [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`symbols:int64`;`nc:num`;
  `env:(string#term)list`;`tms:term list`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`;`pin:int64`;`leftn:num`];;

let ht_ou_facts st =
  let h = ASSUME(list_mk_comb(`ht_ou_live`,ht_ou_args@[st])) in
  MAP_EVERY ASSUME_TAC(butlast(CONJUNCTS(REWRITE_RULE[ht_ou_live] h))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_ou_data](MATCH_MP HT_OU_READ h));;

let ht_ou_advance s t =
  MP_TAC(SPECL(ht_ou_args@[s;t]) HT_OU_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN ht_ou_facts t;;

let ht_ou_name_spec =
 `!pc stack ra ctx symbols nc env tms names types nodes pin leftn name rhs i.
    ~(name = "") /\ ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
          read RIP s = word(pc+523) /\ read RSP s = stack /\ read R14 s = word i)
     (\s. read RIP s = word(pc+536) /\ read RSP s = stack /\ read R14 s = word i /\
          names (val(read RAX s)) name)
     (ht_oc_saved stack)`;;

let HT_OU_NAME = prove
 (ht_ou_name_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_ou_facts `s:x86state` THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) s`;`word i:int64`;`ht_og_slot ctx i s`] HT_OU_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_og_slot];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_OD_CALL)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OU_SMALL) THEN ht_ou_advance `s:x86state` `t:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word_sub stack (word 8):int64`;`word(pc+536):int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ht_og_slot ctx i s`;`name:string`;`rhs:term`] HT_OD_INTRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OD_POST))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`] THEN
  MATCH_MP_TAC HT_OU_SMALL THEN MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[]);;

let ht_ou_frame = new_definition
 `ht_ou_frame stack ctx symbols nc s t <=>
    ht_claim_regs s t /\
    ht_protected [(ht_oc_area stack,3146120); (word_add ctx (word 376),24);(symbols,8*SUC nc)] s t`;;

let HT_OU_JOIN = prove
 (`!stack ctx symbols nc s t u. ht_oc_saved stack s t /\ ht_ou_frame stack ctx symbols nc t u ==>
    ht_ou_frame stack ctx symbols nc s u`,
  REWRITE_TAC[ht_oc_saved;ht_ou_frame;ht_claim_regs;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OU_WRITES = prove
 (`!stack ctx symbols j nc s t.
    j <= nc /\ ht_oi_frame ctx symbols j s t ==> ht_ou_frame stack ctx symbols nc s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE
    [ht_oi_writes;ht_cell;ht_protected;ALL] o MATCH_MP HT_OI_KEEP) THEN
  ASM_REWRITE_TAC[ht_ou_frame;ht_protected;ALL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_OU_REJECT = prove
 (`!stack ctx symbols nc s t. ht_sm_return_frame s t ==> ht_ou_frame stack ctx symbols nc s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ou_frame;ht_sm_return_frame;ht_claim_regs;ht_oc_area] THEN
  HT_PROTECT_TAC);;

let ht_ou_result = new_definition
 `ht_ou_result stack ra ctx symbols nc env tms pin leftn name rhs t <=>
    read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
    (read RAX t = word 0 \/ read RAX t = word 1 /\
     read (memory :> bytes64 (word_add ctx (word 376))) t = word_add pin (word 48) /\
     read (memory :> bytes64 (word_add ctx (word 384))) t = word leftn /\
     read (memory :> bytes64 (word_add ctx (word 392))) t = word 1 /\
     (?i. ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\ read R14 t = word(SUC i)) /\
     ht_od_table symbols nc (CONS (name,rhs) env) tms t)`;;

let ht_ou_insert_spec =
 `!pc stack ra ctx symbols nc env tms names types nodes pin leftn name rhs i j.
    ht_fresh env name /\ ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\
    names (val j) name ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
          read RIP s = word(pc+536) /\ read RSP s = stack /\ read R14 s = word i /\ read RAX s = j)
     (ht_ou_result stack ra ctx symbols nc env tms pin leftn name rhs)
     (ht_ou_frame stack ctx symbols nc)`;;

let HT_OU_INSERT = prove
 (ht_ou_insert_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_ou_facts `s:x86state` THEN
  SUBGOAL_THEN `val(j:int64) <= nc` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `SUC i < 2 EXP 64` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`symbols:int64`;`j:int64`;
    `read (memory :> bytes64 (ht_cell symbols (val (j:int64)))) s`] HT_OI_PROBE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_OI_PROBE_KEEP)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OX_BEFORE)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_saved](ASSUME `ht_og_saved s t`)) THEN
  ht_ou_advance `s:x86state` `t:x86state` THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC;HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OD_BAD) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ou_result] THEN
    MATCH_MP_TAC HT_OU_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OU_REJECT THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`symbols:int64`;`pin:int64`;
      `i:num`;`j:int64`;`leftn:num`] HT_OI_STORE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS;ALL] o
      check (fun h -> fst(strip_comb(concl h)) = `ALLPAIRS:(int64#num->int64#num->bool)->(int64#num)list->(int64#num)list->bool`)) THEN REWRITE_TAC[ALLPAIRS;ALL;ht_cell] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ou_result] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN CONJ_TAC THENL [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC HT_OI_INSTALL THEN MAP_EVERY EXISTS_TAC
      [`ctx:int64`;`t:x86state`;`i:num`;`val(j:int64)`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OU_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OU_WRITES THEN EXISTS_TAC `val(j:int64)` THEN ASM_REWRITE_TAC[]]);;

let HT_OU_INSTALL = prove
 (`!pc stack ra ctx symbols nc env tms names types nodes pin leftn name rhs i.
    ht_fresh env name /\ ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
          read RIP s = word(pc+523) /\ read RSP s = stack /\ read R14 s = word i)
     (ht_ou_result stack ra ctx symbols nc env tms pin leftn name rhs)
     (ht_ou_frame stack ctx symbols nc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let args = ht_ou_args@[`name:string`;`rhs:term`;`i:num`] in
  MP_TAC(SPECL args HT_OU_NAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_fresh];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (args@[`read RAX t`]) HT_OU_INSERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OU_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OU_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_ou_step = new_definition
 `ht_ou_step env fresh tys tms db labels name rhs bs <=>
    ht_opaque_advance (CONS 67 (MAP val (bs:byte list))) (env,fresh,tys,tms,db,labels,NONE) =
    SOME(CONS (name,rhs) env,T,tys,tms,db,labels,NONE)`;;

let ht_ou_introduce_spec =
 `!pc entry stack ra ctx symbols nc env tms names types nodes pin leftn name rhs
    nb tb mb ptr ws a bs b ys tbl result.
    ht_fresh env name /\ (ws = [] \/ ?goal. MAP val ws = ht_expected_term goal) /\
    (!i tm. ht_fz_valid T env name ws tm /\ ht_slot tms i tm /\
         ht_decode_slot (LENGTH tms) (MAP val bs) = SOME(i,MAP val ys) ==>
         ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\ result) ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
          ht_oc_ready T pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_fz_more T stack ctx pin name env tms names types nodes s /\
          ht_ox_source T pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc+422) /\
          read RSP s = stack /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. ht_ou_result stack ra ctx symbols nc env tms pin leftn name rhs s /\
          (read RAX s = word 1 ==> result))
     (ht_ou_frame stack ctx symbols nc)`;;

let HT_OU_INTRODUCE = prove
 (ht_ou_introduce_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_ou_facts `s:x86state` THEN
  MP_TAC(SPECL [`T`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`tms:term list`;`a:int64`;`bs:byte list`;
    `b:int64`;`ys:byte list`;`tbl:int64`;`name:string`;`env:(string#term)list`] HT_FZ_MATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ht_ou_advance `s:x86state` `t:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OD_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_ou_result;EQT_ELIM(WORD_REDUCE_CONV `~(word 0:int64 = word 1)`)] THEN
    MATCH_MP_TAC HT_OU_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OU_REJECT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[]) THEN
  FIRST_ASSUM (MP_TAC o check (vfree_in `result:bool` o concl) o SPECL [`i:num`;`tm:term`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL (ht_ou_args@[`name:string`;`rhs:term`;`i:num`]) HT_OU_INSTALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OU_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_ou_define_spec =
 `!pc entry stack ra ctx symbols nc env tms names types nodes pin leftn name rhs
    nb tb mb ptr ws a bs b ys tbl fresh tys db labels body.
    ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\ ht_fresh env name /\
    ht_fp_side (name,body) /\ MAP val ys = ht_text name /\
    MAP val ws = FST(SND(ht_fp_format body name)) /\ rhs = ht_fz_rhs name tms bs ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
          ht_oc_ready T pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_fz_more T stack ctx pin name env tms names types nodes s /\
          ht_ox_source T pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc+422) /\
          read RSP s = stack /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. ht_ou_result stack ra ctx symbols nc env tms pin leftn name rhs s /\
          (read RAX s = word 1 ==> ht_ou_step env fresh tys tms db labels name rhs bs /\
            (body = NONE \/ body = SOME rhs)))
     (ht_ou_frame stack ctx symbols nc)`;;

let HT_OU_DEFINE = prove
 (ht_ou_define_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  let args,_ = strip_forall ht_ou_define_spec in
  MATCH_MP_TAC(SPECL (fst(chop_list (length args - 5) args) @
    [`ht_ou_step env fresh tys tms db labels name rhs bs /\ (body = NONE \/ body = SOME rhs)`])
    HT_OU_INTRODUCE) THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_FZ_FORMAT THEN MAP_EVERY EXISTS_TAC [`name:string`;`body:term option`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_FZ_BODY) THEN ANTS_TAC THENL
   [REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN ASM_MESON_TAC[];DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  REWRITE_TAC[ht_ou_step] THEN MATCH_MP_TAC HT_OP_DEFINE THEN EXISTS_TAC `i:num` THEN
  ASM_MESON_TAC[]);;
