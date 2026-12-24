(* All three calls to the shared slot decoder in the extension. *)
needs "../outer-proof/opaque_name.ml";;

let ht_op_frame = new_definition
 `ht_op_frame stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11;R14;R15] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24))]`;;

let HT_OP_KEEP = prove
 (`!stack s t. ht_op_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 24),24)] s t`,
  REWRITE_TAC[ht_op_frame;ht_claim_regs] THEN HT_PROTECT_TAC);;

let ht_op_decode_tac steps ret =
  REWRITE_TAC[ALL;ht_op_frame;C_ARGUMENTS;SOME_FLAGS;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC (1--steps) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_opaquegate_mc,HT_OG_EXEC,1022,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc + 1022`;`word_sub stack (word 8):int64`;ret] (steps+1) THEN
  HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let ht_op_intro_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+422) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc+445) /\ read RSP s = stack /\
          read R14 s = word_add a (word(LENGTH bs)) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (ht_op_frame stack)`;;

let HT_OP_INTRO = prove
 (ht_op_intro_spec,
  ht_op_decode_tac 4 `word(pc+445):int64`);;

let ht_op_claim_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+607) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc+626) /\ read RSP s = stack /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (ht_op_frame stack)`;;

let HT_OP_CLAIM = prove
 (ht_op_claim_spec,
  ht_op_decode_tac 3 `word(pc+626):int64`);;

let ht_op_constant_spec =
 `!pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RIP s = word(pc+126) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc+148) /\ read RSP s = stack /\
          read R14 s = a /\ read R15 s = word(LENGTH bs) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (ht_op_frame stack)`;;

let HT_OP_CONSTANT = prove
 (ht_op_constant_spec,
  ht_op_decode_tac 5 `word(pc+148):int64`);;

let HT_OP_EMPTY = prove
 (`!pc n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+626) /\ read RDX s = n)
     (\s. if n = word 0 then read RIP s = word(pc+631) else read RIP s = word(pc+737))
     ht_on_frame`,
  REWRITE_TAC[ht_on_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_og_branch `n:int64 = word 0` 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let HT_OP_RESULT = prove
 (`!n bs s. LENGTH (bs:byte list) < 2 EXP 64 /\ ht_id_result (ht_decode_slot n (MAP val bs)) s /\
    read RDX s = word 0 ==> ?i. read RAX s = word i /\ ht_decode_slot n (MAP val bs) = SOME(i,[])`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `ht_decode_slot n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_id_result;FST;SND] THENL
   [STRIP_TAC THEN UNDISCH_TAC `read RDX s = word 0` THEN
    REWRITE_TAC[ASSUME `read RDX s = word 18446744073709551615`] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[option_INJ;PAIR_EQ] THEN
  MP_TAC(REWRITE_RULE[HT_DECODE_SLOT;ht_abs_index]
    (ASSUME `ht_decode_slot n (MAP val (bs:byte list)) = SOME(i,ys)`)) THEN
  STRIP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_INDEX) THEN
  REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (ys:num list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word(LENGTH(ys:num list)):int64 = word 0` MP_TAC THENL
   [ASM_MESON_TAC[];ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_64;MOD_LT;LENGTH_EQ_NIL]]);;

let HT_OP_SINGLE = prove
 (`!pc n bs. LENGTH (bs:byte list) < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+626) /\ ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (\s. read RIP s = word(pc+737) \/
          read RIP s = word(pc+631) /\
          ?i. read RAX s = word i /\ ht_decode_slot n (MAP val bs) = SOME(i,[]))
     ht_og_saved`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`read RDX s`] HT_OP_EMPTY) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_on_saved] o MATCH_MP HT_ON_KEEP)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_og_saved] THEN DISJ2_TAC THEN MATCH_MP_TAC HT_OP_RESULT THEN ASM_REWRITE_TAC[]);;

let HT_OP_TERM = prove
 (`!tms bs i ys. ht_decode_slot (LENGTH(tms:term list)) bs = SOME(i,ys) ==>
    i < LENGTH tms /\ ?p. ht_slot tms i p`,
  REWRITE_TAC[HT_DECODE_SLOT;ht_abs_index] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
  REWRITE_TAC[ht_slot] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  EXISTS_TAC `EL (LENGTH(tms:term list) - 1 - i) tms` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_OP_DEFINE = prove
 (`!env fresh tys tms db labels name rhs i args.
    ht_intro env name rhs /\
    ht_decode_slot (LENGTH tms) args = SOME(i,ht_text name) /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) ==>
    ht_opaque_advance (CONS 67 args) (env,fresh,tys,tms,db,labels,NONE) =
    SOME(CONS (name,rhs) env,T,tys,tms,db,labels,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_SLOT] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP (ISPEC `tms:term list` HT_ABS_SLOT) (CONJ h k)))) THEN
  SUBGOAL_THEN `ht_read_intro env tms (CONS 67 args) = SOME(name,rhs)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_read_intro;HT_BIND;HT_READ_INDEX;EXISTS_PAIR_THM;HT_SYMBOL;
      HT_OPTION_GUARD;HT_DEST_EQ;HT_SEALED_RHS;option_INJ;option_DISTINCT;PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`d:num`;`ht_text name`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `name:string` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_intro;ht_fresh]) THEN ASM_REWRITE_TAC[ht_fresh] THEN
    MAP_EVERY EXISTS_TAC [`Var (ht_user name) (typeof rhs)`;`rhs:term`] THEN ASM_REWRITE_TAC[ht_fresh];
    ASM_REWRITE_TAC[ht_opaque_advance;NOT_CONS_NIL;ht_kind;HD;ARITH_EQ;ht_bind] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let HT_OP_PUBLISH = prove
 (`!env tys tms db labels name rhs i args.
    ht_history (CONS (name,rhs) env) /\
    ht_decode_slot (LENGTH tms) args = SOME(i,[]) /\
    ht_slot tms i (ht_defeq name rhs) ==>
    ht_opaque_advance (CONS 116 args) (CONS (name,rhs) env,T,tys,tms,db,labels,NONE) =
    SOME(CONS (name,rhs) env,F,tys,tms,CONS ([],ht_defeq name rhs) db,labels,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_SLOT] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP (ISPEC `tms:term list` HT_ABS_SLOT) (CONJ h k)))) THEN
  SUBGOAL_THEN `ht_read_claim tms (CONS 116 args) = SOME([],ht_defeq name rhs)` ASSUME_TAC THENL
   [REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN
    MAP_EVERY EXISTS_TAC [`[d:num]`;`args:num list`] THEN
    REWRITE_TAC[ht_indices;MAP;APPEND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `ht_defeq name rhs = EL d tms` (K ALL_TAC) THEN
  MP_TAC(SPECL [`CONS (name,rhs) env:(string#term)list`;`name:string`;`rhs:term`] HT_DEFEQ_SCOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_origin;FST;SND];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_opaque_advance;NOT_CONS_NIL;ht_kind;HD;ARITH_EQ;ht_bind;
    ht_opaque_claim;ht_newest_claim;FST;SND;ht_matches;ALL;ht_unique_hyps;ACONV_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV);;
