(* The qualified wrappers use different call depths. Express their
   layout requirements at the actual stack pointer of each invocation. *)
needs "../../proof/outer_back.ml";;

let ht_outer_qplace = new_definition
 `ht_outer_qplace a bs pc layout stack classes <=>
    let entry = (pc+15185)+1328 in
    ht_space layout /\
    ALL (nonoverlapping (word_sub stack (word 216),216))
      [(word entry,LENGTH ht_wrapq_mc);(a,LENGTH(bs:byte list));(classes,512)] /\
    ALLPAIRS nonoverlapping
      [(word entry,LENGTH ht_wrapq_mc);(word_sub stack (word 216),224);
       (a,LENGTH bs);(classes,512)] (ht_regions layout)`;;

let ht_outer_slot_place = new_definition
 `ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes <=>
    ht_outer_exit_clear a bs pc stack writes /\
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_outer_clear pc (FST layout) root pins ptr ws axs symbols nc writes`;;

let HT_OUTER_PAYLOAD = prove
 (`!a bs u input c xs more areas.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ALL (nonoverlapping (a,LENGTH bs)) areas ==>
    ALL (nonoverlapping (word_add u (word 1),LENGTH xs)) areas`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(input:byte list)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[HT_TAKE_RECORD;HT_TAKE_LINE]) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC]);;

let ht_oq_space_spec =
 `!a bs pc layout stack classes u input c xs more.
    ht_outer_qplace a bs pc layout stack classes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\ LENGTH xs < 2 EXP 64 - 1 ==>
    ht_wrapper_space layout ht_wrapq_mc ((pc+15185)+1328) stack (word_add u (word 1)) xs classes`;;

let HT_OQ_SPACE = prove
 (ht_oq_space_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_qplace;LET_DEF;LET_END_DEF;ht_wrapper_space;ALLPAIRS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[ALL] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MP_TAC(SPECL [`a:int64`;`bs:byte list`;`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;
      `more:byte list`;`[(word_sub stack (word 216):int64,216)]`] HT_OUTER_PAYLOAD) THEN
    ASM_REWRITE_TAC[ALL] THEN DISCH_THEN MATCH_MP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OUTER_PAYLOAD THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_OUTER_TERM = prove
 (`!env fresh tys tms db ns pending k args tm.
    (k = 100 \/ k = 99) /\ ht_opaque_term env tys tms (CONS k args) = SOME tm ==>
    ht_opaque_advance (CONS k args) (env,fresh,tys,tms,db,ns,pending) =
      SOME(env,fresh,tys,CONS tm tms,db,ns,pending)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_opaque_advance;NOT_CONS_NIL;ht_kind;HD;ARITH_EQ] THEN SIMP_TAC[ht_bind]);;

let HT_OUTER_TERM_TABLE = prove
 (`!pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag tm s.
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms tag s ==>
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh (CONS tm tms) tag s`,
  REWRITE_TAC[ht_outer_extra] THEN MESON_TAC[HT_OD_GROW]);;

let ht_outer_added_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending writes prior old tm s t.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes /\
    ht_outer_suffix a bs u input /\ (val c = 100 \/ val c = 99) /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s /\
    ht_claim_regs s t /\ ht_protected writes s t /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    (read RAX t = word 0 \/
      ht_projection pool prior old s /\ ht_known prior old layout tys (CONS tm tms) t /\
      ht_opaque_term env tys tms (CONS (val c) (MAP val xs)) = SOME tm) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) t`;;

let HT_OUTER_ADDED = prove
 (ht_outer_added_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_slot_place;ht_outer_arrived;HT_OUTER_SPLIT] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_outer_fixed] o CONJUNCT1 o
    REWRITE_RULE[ht_outer_extra] o check (fun h -> fst(strip_comb(concl h)) = `ht_outer_extra`)) THEN
  MP_TAC(SPECL (ht_outer_back_args `writes:(int64#num)list`) HT_OUTER_BACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_eq(lhand(concl h)) &&
    lhs(lhand(concl h)) = `read RAX t:int64` then DISJ_CASES_THEN STRIP_ASSUME_TAC h
    else failwith "status") THENL
   [MATCH_MP_TAC HT_OUTER_REJECT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `read RAX t = word 0`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_OUTER_PASS THEN
  MAP_EVERY EXISTS_TAC [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`;`tys:type list`;
   `CONS tm tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`;
   `read RAX t:int64`] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `val(c:byte) = 100 \/ val c = 99` THEN ITAUT_TAC;
    MATCH_MP_TAC HT_OUTER_EXTEND THEN MAP_EVERY EXISTS_TAC
      [`writes:(int64#num)list`;`input:byte list`;`c:byte`;`prior:num->type->bool`;
       `old:num->term->bool`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OUTER_TERM_TABLE THEN
    MP_TAC(SPECL [`pc:num`;ht_t_ctx;`root:int64`;el 22 ht_outer_params;`ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;
      `symbols:int64`;`nc:num`;`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`;
      `tms:term list`;`SOME(val(c:byte))`;`writes:(int64#num)list`] HT_OUTER_EXTRA_SAFE) THEN
    ASM_REWRITE_TAC[ht_ev_safe] THEN DISCH_THEN(MP_TAC o SPECL [`s:x86state`;`t:x86state`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (fun h -> if concl h = `val(c:byte) = 100 \/ val c = 99` then
       DISJ_CASES_THEN (fun e -> RULE_ASSUM_TAC (REWRITE_RULE[e;ht_outer_flag;ARITH]) THEN
         ASM_REWRITE_TAC[e]) h else failwith "kind");
    MATCH_MP_TAC HT_OUTER_TERM THEN ASM_REWRITE_TAC[]]);;
