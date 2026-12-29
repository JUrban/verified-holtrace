(* Install the symbol after the guard succeeds. The record parser
   checks the name, and the graph comparison checks the full typed
   introduction equation before the symbol table is updated. *)
needs "../../proof/outer_claim.ml";;
needs "../../proof/outer_live.ml";;
needs "../../proof/outer_more.ml";;

let ht_outer_define_place = new_definition
 `ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    let ctx = FST layout in
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let writes = [(ht_oc_area callsp,3146120); (word_add ctx (word 376),24);(symbols,8*SUC nc)] in
    ht_outer_read_place a bs pc stack layout classes root pins /\
    ht_outer_live_place (pc+15185) callsp layout symbols nc /\
    ht_outer_publish_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes /\
    ALL (nonoverlapping (word_add ctx (word 176),8)) writes /\
    ALL (\r. ALL (nonoverlapping r) writes) (ht_proof_regions ctx cells ends room limit)`;;

let ht_outer_install_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s r name pattern tail.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 67 /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s /\
    pending = NONE /\ rest = CONS (name,pattern) tail /\
    ht_outer_guard_frame s r /\ read RIP r = word((pc+15185)+422) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) r`;;

let HT_OUTER_INSTALL = prove
 (ht_outer_install_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_define_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;
    HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_outer_extra;ht_outer_fixed;ht_outer_position;ht_outer_landing]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_common`) h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_GUARD_FRAME) THEN
  let equal = [ASSUME `rest = CONS (name:string,pattern:term option) tail`;ASSUME `pending = (NONE:ht_rule option)`] in
  RULE_ASSUM_TAC (REWRITE_RULE equal) THEN MAP_EVERY ASSUME_TAC equal THEN
  let pins = el 22 ht_outer_params and s = `s:x86state` and i = `LENGTH(env:(string#term)list)` in
  MP_TAC(SPECL [pins;`whole:(string#term option)list`;`env:(string#term)list`;`name:string`;`pattern:term option`;
    `tail:(string#term option)list`] HT_FP_NEXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [pins;i;`name:string`;`pattern:term option`] HT_OUTER_DESCRIPTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL (ht_outer_call_args @ [s;i;`T`;`na:int64`;`ys:byte list`;`ip:int64`;
    `iw:int16 list`;`tp:int64`;`tw:int16 list`]) HT_OUTER_READERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[] THEN STRIP_TAC] THEN
  let stack = `word_sub (word_sub stack (word 24)) (word 8):int64` and pc = `pc+15185`
  and leftn = `LENGTH(tail:(string#term option)list)` and pin = `ht_pin_at root (LENGTH(env:(string#term)list))` in
  let rhs = `ht_fz_rhs name tms xs` in
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ledger] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_ledger`)) THEN
  MP_TAC(SPECL [`pc:num`;stack;mk_var("layout",type_of ht_layout_tm);`root:int64`;pins;
    `symbols:int64`;`nc:num`;`env:(string#term)list`;`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;s;
    `T`;i;`na:int64`;`ys:byte list`;`ip:int64`;`iw:int16 list`;`tp:int64`;`tw:int16 list`;
    `name:string`;pin] HT_OUTER_MORE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_live_place;LET_DEF;LET_END_DEF] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_outer_live_place`)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_read_place;LET_DEF;LET_END_DEF] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_outer_read_place`)) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_fresh] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_fresh`)) THEN
    ASM_REWRITE_TAC[];REWRITE_TAC[] THEN DISCH_TAC] THEN
  let args = [pc;`pc+6691`;stack;`word(pc+54):int64`;ht_t_ctx;`symbols:int64`;`nc:num`;
      `env:(string#term)list`;`tms:term list`;`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;pin;leftn] in
  let inputs = [`nb:int64`;`tb:int64`;`mb:int64`;`ip:int64`;`iw:int16 list`;
      `word_add u (word 1):int64`;`xs:byte list`;`na:int64`;`ys:byte list`;`classes:int64`] in
  MP_TAC(SPECL (args @ [`name:string`;rhs] @ inputs @
      [`fresh:bool`;`tys:type list`;`db:(term list#term)list`;`ns:(num list)list`;`pattern:term option`]) HT_OU_DEFINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPECL (args @ inputs @ [`s:x86state`;`r:x86state`]) HT_OUTER_GUARD_KEEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_LIVE THEN EXISTS_TAC `tys:type list` THEN
      RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_FZ_ADVANCE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_OX_BEFORE THEN ASM_REWRITE_TAC[ht_og_saved]];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ou_result] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (fun g -> FIRST_ASSUM (fun f ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_ou_frame] (MATCH_MP HT_OUTER_GUARD_JOIN (CONJ g f))))) THEN
  FIRST_ASSUM (fun h ->
    let writes = hd(snd(strip_comb(concl(check (fun th -> fst(strip_comb(concl th)) = `ht_protected`) h)))) in
    MATCH_MP_TAC(SPECL (ht_outer_call_args @ [`s:x86state`;writes;`t:x86state`;
      `CONS (name:string,ht_fz_rhs name tms xs) env`;`tail:(string#term option)list`;`T`;
      `db:(term list#term)list`]) HT_OUTER_PUBLISH)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub (a:int64) (word 8)) (word 8) = a`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_eq(lhand(concl h)) &&
    lhs(lhand(concl h)) = `read RAX t:int64` then DISJ_CASES_THEN STRIP_ASSUME_TAC h
    else failwith "status") THENL [ASM_REWRITE_TAC[];DISJ2_TAC] THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_stash;option_DISTINCT]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_stash`) h))) THEN
  FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `read RAX t = word 1`)) THEN
  REWRITE_TAC[ht_ou_step] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fits")) THEN
  MP_TAC(SPECL [`whole:(string#term option)list`;`env:(string#term)list`;`name:string`;
    `pattern:term option`;rhs;`tail:(string#term option)list`] HT_FP_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
  ASM_REWRITE_TAC[ht_outer_position;BITVAL_CLAUSES;LENGTH;CONJUNCT1(SPEC_ALL HT_PIN_CURSOR)] THEN
  FIRST_ASSUM (fun h ->
    let w = hd(snd(strip_comb(concl(check (fun th -> fst(strip_comb(concl th)) = `ht_protected`) h)))) in
    CONJ_TAC THENL
     [MATCH_MP_TAC HT_STORE_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;w] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 176:int64`);
          w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN ASM_REWRITE_TAC[]]));;

let ht_outer_define_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 67 /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_DEFINE = prove
 (ht_outer_define_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;
    HT_OUTER_SPLIT;ht_outer_extra;ht_outer_fixed;ht_outer_position]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 67`;ht_outer_select;ARITH;
      ht_outer_landing] (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  FIRST_ASSUM (fun h ->
   let z = lhs(lhand(concl h)) in
   if is_iff(concl h) && rand(concl h) = `pending = (NONE:ht_rule option)` then
   HT_CHAIN_TAC (BETA_RULE(SPECL [`pc+15185`;ht_t_ctx;z;`word(LENGTH(rest:(string#term option)list)):int64`]
    HT_OUTER_GUARD)) else failwith "pending") THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC HT_OUTER_ABORT THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_GUARD_FRAME) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_outer_return_to;ht_drive_saved;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `pending = (NONE:ht_rule option)` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC (fst(EQ_IMP_RULE h))) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?name pattern tail. rest = CONS (name:string,pattern:term option) tail` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rest:(string#term option)list` list_CASES) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN FIRST_ASSUM CONTR_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_outer_call_args @ [`s:x86state`;`r:x86state`;`name:string`;
    `pattern:term option`;`tail:(string#term option)list`]) HT_OUTER_INSTALL) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;
