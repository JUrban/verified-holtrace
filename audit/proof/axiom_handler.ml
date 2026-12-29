(* The physical slot numbered n-1 denotes EL 0 of the newest-first
   term list. No assertion about this term comes from the trace header. *)
needs "../../proof/axiom_stream.ml";;
needs "../../proof/axiom_publish.ml";;

let ht_xa_welltyped = new_definition
 `ht_xa_welltyped axs <=> !p. ht_xa_allow axs p ==> ht_wt p /\ typeof p = Bool`;;

let HT_XA_STEP = prove
 (`!axs env fresh tys tms db ns.
    ht_xa_welltyped axs /\ LENGTH tms < 2 EXP 64 /\ ~(LENGTH tms = 0) /\
    ht_xa_allow axs (EL 0 tms) ==>
    ht_ax_step (ht_xa_allow axs) [88;33] (env,fresh,tys,tms,db,ns,NONE) =
    SOME(env,F,tys,tms,CONS ([],EL 0 tms) db,ns,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_xa_welltyped] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_read_claim tms [116;33] = SOME([],EL 0 tms)` ASSUME_TAC THENL
   [REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN MAP_EVERY EXISTS_TAC [`[0]`;`[33]`] THEN
    REWRITE_TAC[ht_indices;MAP;APPEND] THEN EXISTS_TAC `[]:num list` THEN
    ASM_REWRITE_TAC[ht_index;NOT_CONS_NIL;HD;TL;ht_short;ARITH;LT_NZ];
    ASM_SIMP_TAC[ht_ax_step;NOT_CONS_NIL;HD;TL;ht_ax_publish;ht_bind]]);;

let HT_XA_SAVED = prove
 (`!stack s t. ht_og_saved s t ==> ht_oc_saved stack s t`,
  REWRITE_TAC[ht_og_saved;ht_oc_saved;ht_protected;READ_COMPONENT_COMPOSE] THEN
  MESON_TAC[]);;

let ht_xa_prefix_spec =
 `!pc entry stack ctx nb tb mb axs names types nodes tms a xs u more wait.
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3421) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\
          read R12 s = u /\ read R13 s = word(LENGTH more) /\
          ht_input s a xs /\ ht_input s u more /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
          ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s)
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+3573) \/
           read RIP s = word(pc+3560) /\ read R14 s = word(LENGTH tms-1) /\ ~(LENGTH tms = 0) /\
           wait = word 0 /\ xs = [word 33] /\ ht_xa_allow axs (EL 0 tms) /\
           ?rest. more = CONS (word 116) (CONS (word 33) (CONS (word 10) rest))))
     (ht_oc_saved stack)`;;

let HT_XA_PREFIX = prove
 (ht_xa_prefix_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`a:int64`;`xs:byte list`;`u:int64`;`more:byte list`;
                `wait:int64`;`LENGTH(tms:term list)`] HT_XR_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_saved;ht_claim_regs] h) THEN
    ASSUME_TAC(MATCH_MP (SPEC `stack:int64` HT_XA_SAVED) h))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h))) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_XA_MOVE (CONJ h k))))) THEN
  MP_TAC(SPECL [`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `axs:num->int64#int16 list`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`tms:term list`;`LENGTH(tms:term list)-1`;`EL 0 (tms:term list)`] HT_XA_CHOOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ht_slot;SUB_REFL] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_XA_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_xa_frame = new_definition
 `ht_xa_frame stack ctx cells ends room limit s t <=>
    read RBX t = read RBX s /\
    ht_protected [(ht_oc_area stack,3146120); (word_add ctx (word 176),8);
        (word_add ctx (word 392),8);(cells,8*room);(ends,8*(limit+1))] s t`;;

let HT_XA_JOIN = prove
 (`!stack ctx cells ends room limit s t v.
    ht_oc_saved stack s t /\ ht_xa_effect ctx cells ends room limit t v ==>
    ht_xa_frame stack ctx cells ends room limit s v`,
  REWRITE_TAC[ht_oc_saved;ht_xa_effect;ht_xa_frame;ht_claim_regs;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_xa_handler_spec =
 `!pc entry stack ra ctx nb tb mb axs names types nodes tms a xs u more wait
     cells ends used room limit db env fresh tys ns pending.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ht_xa_welltyped axs /\ (wait = word 0 ==> pending = NONE) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+3421) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\
          read R12 s = u /\ read R13 s = word(LENGTH more) /\
          ht_input s a xs /\ ht_input s u more /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
          ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s /\
          (!t. ht_protected [(ht_oc_area stack,3146120)] s t ==>
               ht_ot_data pc stack ra ctx cells ends used room limit tms db t))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read R12 s = u /\ read R13 s = word(LENGTH more) /\ read RAX s = word 0 \/
           ?rest. more = CONS (word 116) (CONS (word 33) (CONS (word 10) rest)) /\
             xs = [word 33] /\ pending = NONE /\ wait = word 0 /\
             ~(LENGTH tms = 0) /\ ht_xa_allow axs (EL 0 tms) /\
             read R12 s = word_add u (word 3) /\ read R13 s = word(LENGTH rest) /\
             (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
              read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
              read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
              ht_archive cells ends (SUC used) tms (CONS ([],EL 0 tms) db) s /\
              ht_ax_step (ht_xa_allow axs) [88;33] (env,fresh,tys,tms,db,ns,pending) =
              SOME(env,F,tys,tms,CONS ([],EL 0 tms) db,ns,NONE))))
     (ht_xa_frame stack ctx cells ends room limit)`;;

let HT_XA_HANDLER = prove
 (ht_xa_handler_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `axs:num->int64#int16 list`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`tms:term list`;`a:int64`;`xs:byte list`;`u:int64`;`more:byte list`;
    `wait:int64`] HT_XA_PREFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_oc_saved;ht_claim_regs](ASSUME `ht_oc_saved stack s t`)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_ot_data] h))] THEN
  STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_XA_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`stack:int64`;`ctx:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
      `s:x86state`;`t:x86state`;`v:x86state`] HT_OT_REJECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_ot_frame;ht_claim_regs])] THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_xa_frame];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`room:num`;`limit:num`;`tms:term list`;`db:(term list#term) list`;
    `LENGTH(tms:term list)-1`;`EL 0 (tms:term list)`;`u:int64`;`LENGTH(rest:byte list)`] HT_XA_PUBLISH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_slot;SUB_REFL] THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[LENGTH];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISJ2_TAC THEN EXISTS_TAC `rest:byte list` THEN ASM_SIMP_TAC[HT_XA_STEP];
    MATCH_MP_TAC HT_XA_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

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
