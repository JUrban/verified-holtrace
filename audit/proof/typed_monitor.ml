(* The declaration comparator receives its references from the actual
   live dictionaries and its descriptor from the original vector array. *)
needs "../../proof/typed_subset.ml";;
needs "../../proof/outer_tables.ml";;

let ht_td_monitor = new_definition
 `ht_td_monitor pc stack layout base vs <=>
    let ctx = FST layout in
    let area = ht_an_scratch stack in
    ht_space layout /\
    ALL (nonoverlapping area) (ht_regions layout) /\
    ALL (nonoverlapping area)
      [(word(pc+25720),147);(word(pc+15185),3578);(ctx,512);(word(pc+6691),316);(stack,8)] /\
    ALL (nonoverlapping (word_add ctx (word 496),16)) [(word(pc+25720),147);(stack,8)] /\
    ht_td_vector_clear base vs [area] /\
    ALL (\v. LENGTH(SND v) < 2 EXP 64) vs`;;

let HT_TD_MONITOR_HEAD = prove
 (`!pc stack layout base vs pin ptr ws rest.
    ht_td_monitor pc stack layout base vs /\ ht_td_window base vs pin (CONS (ptr,ws) rest) ==>
    LENGTH ws < 2 EXP 64 /\ nonoverlapping (ht_an_scratch stack) (pin,16)`,
  SUBGOAL_THEN
   `!pre base rest writes. ht_td_vector_clear base (APPEND pre rest) writes ==>
      ht_td_vector_clear (word_add base (word(16 * LENGTH pre))) rest writes`
   ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;LENGTH;MULT_CLAUSES;WORD_ADD_0;ht_td_vector_clear] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL
       [`word_add base (word 16):int64`;`rest:(int64#int16 list)list`;`writes:(int64#num)list`]) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_SYM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_monitor;ht_td_window;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `vs:(int64#int16 list)list`)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (MP_TAC o MATCH_MP h)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL_APPEND;ALL;SND]) THEN
  REWRITE_TAC[ht_td_vector_clear;ht_sg_clear;ht_an_scratch;ALL;
    WORD_RULE `word_add (word_sub p (word 352)) (word 352):int64 = p`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let ht_td_monitor_spec =
 `!pc stack layout base vs pin ptr ws rest s ra tys tms names types nodes.
    ht_td_monitor pc stack layout base vs /\
    ht_td_window base vs pin (CONS (ptr,ws) rest) /\ ht_td_vectors base vs s /\
    ht_an_cursor (FST layout) pin (SUC(LENGTH rest)) s /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+6691)) ht_expect_mc /\
    read (memory :> bytes64 stack) s = ra /\
    ht_sg_stores layout tys tms names types nodes s /\ LENGTH tms < 2 EXP 64 ==>
    ht_an_ready (pc+25720) (pc+15185) (pc+6691) stack ra (FST layout) pin (LENGTH rest)
      (read (memory :> bytes64 (FST layout)) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
      ptr ws names types nodes tms s`;;

let HT_TD_MONITOR_CTX = prove
 (`!stack ctx. nonoverlapping (ht_an_scratch stack) (ctx,512) ==>
    nonoverlapping (ht_an_scratch stack) (ctx,408) /\
    nonoverlapping (word_add ctx (word 496),8) (ht_an_scratch stack) /\
    nonoverlapping (word_add ctx (word 504),8) (ht_an_scratch stack)`,
  REWRITE_TAC[ht_an_scratch] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_TD_MONITOR = prove
 (ht_td_monitor_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_MONITOR_HEAD (CONJ h k)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF;ALL] o GEN_REWRITE_RULE I [ht_td_monitor]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_MONITOR_CTX) THEN
  ASM_REWRITE_TAC[ht_an_ready;ALL;GSYM ADD_ASSOC;ARITH] THEN
  CONJ_TAC THENL [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
  let w = `[ht_an_scratch stack]` and s = `s:x86state` and u = `u:x86state` in
  MP_TAC(SPECL [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;s;u;
    `word_sub stack (word 3146112):int64`;`3146112`] HT_SHARED_REFS) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ht_an_scratch]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF])] THEN
  MP_TAC(SPECL [`vs:(int64#int16 list)list`;`base:int64`;w;s;u] HT_TD_VECTORS_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> STRIP_ASSUME_TAC
    (REWRITE_RULE[ht_td_vectors;HT_TD_VECTOR] (check (vfree_in u o concl) (MATCH_MP HT_TD_WINDOW_READ (CONJ h k)))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_an_cursor]) THEN
  ASM_REWRITE_TAC[ht_an_cursor] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ALL;fst HT_ANCHOR_EXEC;fst HT_OG_EXEC;fst HT_EXPECT_EXEC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ht_an_scratch]) THEN REWRITE_TAC[ht_an_scratch] THEN NONOVERLAPPING_TAC);;

let HT_TD_MONITOR_USED = prove
 (`!ctx cells ends room limit tms db tm s.
    ht_proof_store ctx cells ends room limit tms (CONS ([],tm) db) s ==>
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    ?n. SUC n < 2 EXP 64 /\ ht_archive cells ends (SUC n) tms (CONS ([],tm) db) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_proof_store] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < used` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o SPECL [`LENGTH(db:(term list#term)list)`;`[]:term list,tm:term`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [ht_archive]) THEN
    REWRITE_TAC[HT_SLOT_CONS] THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_IDS_LENGTH) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  EXISTS_TAC `used-1` THEN ASM_SIMP_TAC[ARITH_RULE `0 < n ==> SUC(n-1) = n`] THEN ASM_ARITH_TAC);;

let HT_TD_MONITOR_SOURCE = prove
 (`!ctx ds req s cells ends room limit tms db tm.
    ht_tg_status ctx ds req s /\ LENGTH db < 2 EXP 64 /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    ht_proof_store ctx cells ends room limit tms db s /\
    (ht_an_source ctx tms tm s \/ req = HIdle /\ ?before. db = CONS ([],tm) before)
    ==> ht_an_source ctx tms tm s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add ctx (word 392))) s = word 0` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_tg_status;LET_DEF;LET_END_DEF;ht_dr_pending;ht_dr_request]) THEN
    ASM_MESON_TAC[distinctness "ht_request"];ALL_TAC] THEN
  UNDISCH_THEN `db = CONS ([]:term list,tm:term) before` SUBST_ALL_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_MONITOR_USED) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_AN_ARCHIVE (CONJ h k)))) THEN
  REWRITE_TAC[ht_an_source] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[ht_an_reference] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`SUC(LENGTH(before:(term list#term)list))`;`n:num`;`cells:int64`;`ends:int64`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_REWRITE_TAC[LENGTH]);;

let HT_TD_CURSOR_HEAD = prove
 (`!ctx ds base vs s.
    ht_td_required job ctx ds base vs s /\
    ~(read (memory :> bytes64 (word_add ctx (word 504))) s = word 0) ==>
    ?pin ptr ws rest.
      ht_td_window base vs pin (CONS (ptr,ws) rest) /\
      ht_an_cursor ctx pin (SUC(LENGTH rest)) s /\ SUC(LENGTH rest) < 2 EXP 64 /\
      ht_task_anchors job ds (CONS (MAP val ws) (ht_td_words rest))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_required] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rest:(int64#int16 list)list` (cases "list")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_an_cursor;LENGTH]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_td_words;MAP;SND;LENGTH]) THEN
  REWRITE_TAC[ht_td_words] THEN ASM_MESON_TAC[]);;

let ht_td_monitor_call_spec =
 `!pc stack layout base vs tys tms tm ds.
    ht_td_monitor pc stack layout base vs /\ ht_indexed ds /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) /\
    LENGTH tms < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
          bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          bytes_loaded s (word(pc+6691)) ht_expect_mc /\
          read (memory :> bytes64 stack) s = word(pc+54) /\
          ht_td_required job (FST layout) ds base vs s /\ ht_td_vectors base vs s /\
          ~(read (memory :> bytes64 (word_add (FST layout) (word 504))) s = word 0) /\
          read RIP s = word(pc+25779) /\ read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = FST layout /\
          ht_decls layout tys tms s /\ ht_an_source (FST layout) tms tm s)
     (\s. read RIP s = word(pc+54) /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          ht_td_required job (FST layout) ds base vs s)
     (ht_anchor_effect stack (FST layout))`;;

let ht_td_fetch k = vsubst [ht_at_ctx,`ctx:int64`] (if k = 0 then `read (memory :> bytes64 ctx) s`
  else vsubst [mk_small_numeral k,`k:num`] `read (memory :> bytes64 (word_add ctx (word k))) s`);;

let HT_TD_MONITOR_CALL = prove
 (ht_td_monitor_call_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_CURSOR_HEAD (CONJ h k)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  let addr = [`pc+25720`;`pc+15185`;`pc+6691`;`stack:int64`;`word(pc+54):int64`;ht_at_ctx;
    `pin:int64`] @ map ht_td_fetch [0;32;64] in
  MP_TAC(SPECL (addr @ [`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`tms:term list`;
      `tm:term`;`ds:ht_entry list`;`base:int64`;`vs:(int64#int16 list)list`;
      `rest:(int64#int16 list)list`]) HT_TD_VECTOR_FINISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:ht_entry` THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+25720)+59 = pc+25779`] THEN MATCH_MP_TAC HT_TD_MONITOR THEN
    MAP_EVERY EXISTS_TAC [`base:int64`;`vs:(int64#int16 list)list`;`tys:type list`] THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]]);;
