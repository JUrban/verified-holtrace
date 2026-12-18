(* The unmatched path leaves the cursor just after X. On a match the
   following t is consumed even if the archive has reached capacity. *)
needs "../../proof/outer_patterns.ml";;

let HT_XA_TAIL = prove
 (`!more tail. more = CONS (word 116) (CONS (word 33) (CONS (word 10) tail))
     ==> ht_take_record more = SOME(word 116,[word 33],tail)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[HT_TAKE_RECORD;ht_take_line] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[ht_print;ARITH;ht_bind]);;

let HT_XA_TAIL_INPUT = prove
 (`!s v more tail.
    more = CONS (word 116) (CONS (word 33) (CONS (word 10) tail)) /\ ht_input s v more ==>
    ht_input s (word_add v (word 3)) tail`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[HT_INPUT_CONS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN MESON_TAC[]);;

let HT_OUTER_XREJECT = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs c args st s.
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) (word 0) s /\
    ht_drive_saved stack ra b x y s ==>
    eventually x86 (ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u c args xs st) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let body = `word_sub stack (word 24):int64` in
  MP_TAC(SPECL [`u:int64`;`xs:byte list`;`pc:num`;body;ht_t_ctx;`0`;`ht_initial`;`word 0:int64`]
      HT_OUTER_POST) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN HT_CHAIN_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ht_og_now THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_outer_next;ht_drive_saved;READ_COMPONENT_COMPOSE]);;

let HT_OUTER_PAIR = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole v c xs more st s tail.
    val c = 88 /\ xs = [word 33] /\
    more = CONS (word 116) (CONS (word 33) (CONS (word 10) tail)) /\
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add v (word 3)) tail
       (CONS (val c) (MAP val xs)) st) s ==>
    eventually x86 (ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole v c xs more st) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP HT_XA_TAIL) MP_TAC))) THEN
  SPEC_TAC(`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  REWRITE_TAC[ht_outer_after;ht_outer_next] THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun h -> DISJ1_TAC THEN ACCEPT_TAC h) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`tail:byte list`;`st':(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option`] THEN
  ASM_REWRITE_TAC[ht_ax_tail;ht_ax_cursor;LENGTH;ARITH]);;

let ht_outer_x_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_suffix a bs u input /\ val c = 88 /\
    ht_xa_place (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) axs /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_next pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) c xs more
       (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_X = prove
 (ht_outer_x_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_claim_place;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let s = `s:x86state` and t = `t:x86state` and sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  let next = `word_add u (word(2 + LENGTH(xs:byte list))):int64` in
  let ctx x = mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),x) in
  let wait = subst [ctx `word 152:int64`,`a:int64`] `read (memory :> bytes64 a) s` in
  MP_TAC(SPECL (ht_outer_call_args @ [s]) HT_OUTER_AX_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_arrived;
    HT_OUTER_SPLIT;HT_OUTER_VIEW;ht_outer_extra;ht_outer_fixed;ht_outer_position;ht_proof_store]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_arrived`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_common]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_common`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(c:byte) = 88`;ht_outer_select;ARITH;
      ht_outer_landing] (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_stash] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_stash`)) THEN
  MP_TAC(SPECL [`pc+15185`;`pc+6691`;sp;`word(pc+54):int64`;ht_t_ctx;`nb:int64`;`tb:int64`;`mb:int64`;
    `axs:num->int64#int16 list`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `tms:term list`;`word_add u (word 1):int64`;`xs:byte list`;next;`more:byte list`;wait;
    `cells:int64`;`ends:int64`;`used:num`;`room:num`;`limit:num`;`db:(term list#term)list`;
    `env:(string#term)list`;`fresh:bool`;`tys:type list`;`ns:(num list)list`;`pending:ht_rule option`]
      HT_XA_HANDLER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC t THEN DISCH_TAC THEN MATCH_MP_TAC HT_OUTER_ARCHIVE THEN
    EXISTS_TAC s THEN ASM_REWRITE_TAC[ht_ot_data];ALL_TAC] THEN
  X_GEN_TAC t THEN REWRITE_TAC[ht_xa_frame;
      WORD_RULE `word_add (word_sub (a:int64) (word 8)) (word 8) = a`] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = mk_list([mk_pair(mk_comb(`ht_oc_area`,sp),`49544`);
    mk_pair(ctx `word 176:int64`,`8`);mk_pair(ctx `word 392:int64`,`8`);
    `(cells:int64,8*room)`;`(ends:int64,8*(limit+1))`],`:int64#num`) in
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_conj(lhand(concl h)) then MP_TAC h
    else failwith "cursor") THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `tail:byte list` (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))) THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_publish_place] o
      check (fun h -> fst(dest_const(fst(strip_comb(concl h)))) = "ht_outer_publish_place")) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_base;ht_ev_save;ht_ev_extra] o
      check (fun h -> fst(dest_const(fst(strip_comb(concl h)))) = "ht_outer_base")) THEN
    MP_TAC(SPECL (ht_outer_back_args w) HT_OUTER_BACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ht_claim_regs];STRIP_TAC] THEN
    MATCH_MP_TAC HT_OUTER_XREJECT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `read RAX t = word 0`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_OUTER_PAIR THEN EXISTS_TAC `tail:byte list` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_outer_call_args @ [s;w;t;`env:(string#term)list`;`rest:(string#term option)list`;`F`;
    `CONS ([],EL 0 tms) db:(term list#term)list`;mk_comb(mk_comb(`word_add:int64->int64->int64`,next),`word 3:int64`);
    `tail:byte list`]) HT_OUTER_WRITE) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_XA_TAIL) THEN
  MP_TAC(ISPECL (map (fun i -> el i ht_outer_prefix_args) (3--16) @ ht_outer_row) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ISPECL (map (fun i -> el i ht_outer_prefix_args) (3--16) @
    [next;`more:byte list`;`word 116:byte`;`[word 33]:byte list`;`tail:byte list`]) HT_OUTER_CURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [s;next;`more:byte list`;`tail:byte list`] HT_XA_TAIL_INPUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;next;`more:byte list`;`word 116:byte`;
    `[word 33]:byte list`;`tail:byte list`] HT_OUTER_SUFFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_X_ASSUM (fun h -> if is_disj(concl h) && is_eq(lhand(concl h)) &&
    lhs(lhand(concl h)) = `read RAX t:int64` then DISJ_CASES_THEN STRIP_ASSUME_TAC h
    else failwith "status") THEN
  let normal = [ASSUME `val(c:byte) = 88`;ASSUME `xs = [word 33]:byte list`;ASSUME `pending = (NONE:ht_rule option)`;
     LENGTH;MAP;ARITH;WORD_RULE `word_add (word_sub (a:int64) (word 8)) (word 8) = a`] in
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `nc:num` then SUBST_ALL_TAC h else failwith "nc") THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `more:byte list` then SUBST_ALL_TAC h else failwith "more") THEN
  RULE_ASSUM_TAC (REWRITE_RULE normal) THEN ASM_REWRITE_TAC normal THEN
  ASM_REWRITE_TAC[prove (`val (word 33:byte) = 33`,CONV_TAC WORD_REDUCE_CONV)] THEN
  (DISJ2_TAC ORELSE ALL_TAC) THEN
  let s = `s:x86state` and t = `t:x86state` in
  FIRST_ASSUM (fun h ->
    let w = hd(snd(strip_comb(concl(check (fun th -> fst(strip_comb(concl th)) = `ht_protected`) h)))) in
    MP_TAC(SPECL [ht_t_ctx;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;w;s;t] HT_OUTER_HEADER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    MAP_EVERY (fun off -> MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),off);w;s;t]
      HT_OUTER_WORD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC]) [`word 376:int64`;`word 384:int64`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
    ASM_REWRITE_TAC[ht_outer_position;BITVAL_CLAUSES;ht_proof_store;LENGTH;ARITH;ARITH_RULE `SUC n <= m <=> n < m`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC s THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `SUC used` THEN ASM_REWRITE_TAC[ARITH_RULE `SUC n <= m <=> n < m`]]));;
