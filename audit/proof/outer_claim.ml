(* The t immediately associated with an accepted C is checked against
   the definition theorem of the newest declaration. *)
needs "../../proof/outer_publish.ml";;
needs "../../proof/outer_archive.ml";;
needs "../../proof/outer_more.ml";;

let ht_outer_claim_place = new_definition
 `ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    let ctx = FST layout in
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let writes = [(ht_oc_area callsp,3146120); (word_add ctx (word 176),8);
        (word_add ctx (word 392),8);(cells,8*room);(ends,8*(limit+1))] in
    nc = ht_outer_names layout /\ ht_outer_read_place a bs pc stack layout classes root pins /\
    ht_outer_archive_place (pc+15185) callsp ctx cells ends room limit /\
    ht_ob_layout (pc+15185) callsp ctx cells ends room limit /\
    ht_outer_publish_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ALL (nonoverlapping (word_add ctx (word 376),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 384),8)) writes`;;

let ht_outer_claim_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 116 /\ fresh /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_CLAIM = prove
 (ht_outer_claim_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_claim_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (ASSUME_TAC o SYM o check (fun h -> is_eq(concl h) && lhs(concl h) = `nc:num`)) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;ht_ledger;
    HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_outer_extra;ht_outer_fixed;ht_outer_position;ht_proof_store]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_common`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 116`;ht_outer_select;ARITH;
      ASSUME `fresh:bool`;ht_outer_landing] (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  SUBGOAL_THEN `pending = (NONE:ht_rule option) /\ ~(env:(string#term)list = [])` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?name rhs old. env = CONS (name:string,rhs:term) old` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `env:(string#term)list` list_CASES) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM];ALL_TAC] THEN
  let env = `env:(string#term)list` and old = `old:(string#term)list` in
  FIRST_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = env
    then RULE_ASSUM_TAC (REWRITE_RULE[h;ASSUME `fresh:bool`;ASSUME `pending = (NONE:ht_rule option)`]) THEN
      MAP_EVERY ASSUME_TAC [h;ASSUME `fresh:bool`;ASSUME `pending = (NONE:ht_rule option)`] else failwith "env") THEN
  let pins = el 22 ht_outer_params and s = `s:x86state` and i = `LENGTH(old:(string#term)list)` in
  MP_TAC(SPECL [pins;`whole:(string#term option)list`;old;`name:string`;`rhs:term`;
    `rest:(string#term option)list`] HT_FP_LAST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `pattern:term option`
       (CONJUNCTS_THEN2 (LABEL_TAC "fits") ASSUME_TAC))))] THEN
  MP_TAC(SPECL [pins;i;`name:string`;`pattern:term option`] HT_OUTER_DESCRIPTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL (ht_outer_call_args @ [s;i;`F`;`na:int64`;`ys:byte list`;`ip:int64`;
    `iw:int16 list`;`tp:int64`;`tw:int16 list`]) HT_OUTER_READERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH];DISCH_THEN (STRIP_ASSUME_TAC o
     REWRITE_RULE[ASSUME `env = CONS (name:string,rhs:term) old`])] THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_stash;option_DISTINCT]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_stash`) h))) THEN
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  MP_TAC(SPECL [`pc:num`;sp;mk_var("layout",type_of ht_layout_tm);`root:int64`;pins;
    `symbols:int64`;`nc:num`;`CONS (name:string,rhs:term) old`;`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;s;
    `F`;i;`na:int64`;`ys:byte list`;`ip:int64`;`iw:int16 list`;`tp:int64`;`tw:int16 list`;
    `name:string`;`ht_pin_at root (SUC(LENGTH(old:(string#term)list)))`] HT_OUTER_MORE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_read_place;LET_DEF;LET_END_DEF] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_outer_read_place`)) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o check (fun h ->
      fst(strip_comb(concl h)) = `ALL:((int64#num)->bool)->(int64#num)list->bool` &&
      vfree_in `symbols:int64` (concl h))) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_fresh] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_fresh`)) THEN
    ASM_REWRITE_TAC[];REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`pc+15185`;`pc+6691`;sp;`word(pc+54):int64`;ht_t_ctx;
      `ht_pin_at root (SUC(LENGTH(old:(string#term)list)))`;`nb:int64`;`tb:int64`;`mb:int64`;
      `tp:int64`;`tw:int16 list`;`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`tms:term list`;`word_add u (word 1):int64`;`xs:byte list`;
      `classes:int64`;`cells:int64`;`ends:int64`;`used:num`;`room:num`;`limit:num`;
      `db:(term list#term)list`;`old:(string#term)list`;`name:string`;`rhs:term`;
      `tys:type list`;`ns:(num list)list`] HT_OT_CLAIM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REMOVE_THEN "fits" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_fp_format;ht_declaration_pin;MAP_EQ_NIL]) THEN ASM_REWRITE_TAC[ht_fp_format;ht_declaration_pin];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN MATCH_MP_TAC HT_OUTER_ARCHIVE THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_ot_data];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_ot_frame] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (fun h ->
    let writes = hd(snd(strip_comb(concl(check (fun th -> fst(strip_comb(concl th)) = `ht_protected`) h)))) in
    MATCH_MP_TAC(SPECL (ht_outer_call_args @ [`s:x86state`;writes;`t:x86state`;
      `CONS (name:string,rhs:term) old`;`rest:(string#term option)list`;`F`;
      `CONS ([],ht_defeq name rhs) db:(term list#term)list`]) HT_OUTER_PUBLISH)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub (a:int64) (word 8)) (word 8) = a`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_eq(lhand(concl h)) &&
    lhs(lhand(concl h)) = `read RAX t:int64` then DISJ_CASES_THEN STRIP_ASSUME_TAC h
    else failwith "status") THENL [ASM_REWRITE_TAC[];DISJ2_TAC] THEN
  let s = `s:x86state` and t = `t:x86state` in
  FIRST_ASSUM (fun h ->
    let w = hd(snd(strip_comb(concl(check (fun th -> fst(strip_comb(concl th)) = `ht_protected`) h)))) in
    MP_TAC(SPECL [ht_t_ctx;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;w;s;t] HT_OUTER_HEADER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    MAP_EVERY (fun off -> MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),off);w;s;t]
      HT_OUTER_WORD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC]) [`word 376:int64`;`word 384:int64`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_ot_step;LENGTH]) THEN
    ASM_REWRITE_TAC[ht_outer_position;BITVAL_CLAUSES;ht_proof_store;LENGTH;ARITH_RULE `SUC n <= m <=> n < m`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `SUC used` THEN ASM_REWRITE_TAC[ARITH_RULE `SUC n <= m <=> n < m`]]));;
