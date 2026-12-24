(* Dispatch addresses are offsets in the separately asserted runtime.
   On each non-halting instruction the continuation requires exactly
   the stack and PC in rq_step. It also covers early rejection. *)
needs "../../proof/rq_contract.ml";;

let rq_offsets = [417;437;453;477;493;509;412;538;554;569;607;645;691;
                  699;732;752;774;792];;

let rq_op_goal op =
  let tm = `!pc z stk l d t m n h p k j v w vs x y post.
    rq_guard pc z stk l d m post /\
    rq_state l d m h p (CONS v (CONS w vs)) /\
    h+16 <= p /\ k < 65536 /\ j < 65536 /\
    rq_next pc z stk l d t m n
      (FST(rq_step (op,k,j) (CONS v (CONS w vs))))
      (SND(rq_step (op,k,j) (CONS v (CONS w vs)))) post
    ==> rq_at pc (word(pc+entry)) z stk m (word d) t (word n)
             (word h) (word p) (word j) (word k)
             (rq_get m p) (rq_get m (p+8)) x y post` in
  let goal = vsubst [mk_small_numeral op,`op:num`;
                      mk_small_numeral(el op rq_offsets),`entry:num`] tm in
  rhs(concl(REWRITE_CONV[rq_step;ARITH_EQ;LET_DEF;LET_END_DEF;HD;TL;FST;SND] goal));;

let RQ_SUB = prove
 (`!a b. b <= a ==> word_sub (word a:int64) (word b) = word(a-b)`,
  SIMP_TAC[WORD_SUB]);;

let RQ_VAL = REWRITE_RULE[DIMINDEX_64] (INST_TYPE [`:64`,`:N`] VAL_WORD_EQ);;

let RQ_OP_START =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_state;LENGTH;rq_stacked] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "rq_state")) THEN
  SUBGOAL_THEN `8 <= p /\ p+16 < 2 EXP 64 /\ h+16 < 2 EXP 64 /\
                k < 2 EXP 64 /\ j < 2 EXP 64 /\ p-8+8=p /\ p < 2 EXP 64 /\
                d < 2 EXP 64` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC;ALL_TAC];;

let RQ_BAD_TAC = FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP RQ_GUARD_BAD);;

let RQ_SEP_TAC =
  FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP RQ_GUARD_SEP) THEN ASM_ARITH_TAC;;

let RQ_NATIVE_TAC offset =
  let th = REWRITE_RULE[IMP_IMP] (RQ_BLOCK offset) in
  MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
  ASM_SIMP_TAC[GSYM WORD_ADD;RQ_SUB;RQ_VAL;VAL_WORD_SUB_EQ_0;
               GSYM rq_put;GSYM rq_get] THEN TRY RQ_SEP_TAC;;

let RQ_PUT_TAC =
  FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP RQ_NEXT_PUT) THEN
  ASM_REWRITE_TAC[rq_stacked;LENGTH] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ASM_ARITH_TAC;;

let RQ_PUSH_OP = prove
 (rq_op_goal 1,
  RQ_OP_START THEN RQ_NATIVE_TAC 437 THEN
  REWRITE_TAC[GSYM MULT_2] THEN RQ_PUT_TAC THEN
  MATCH_MP_TAC RQ_ATOM_REP THEN ASM_ARITH_TAC);;

let RQ_CALL_OP = prove
 (rq_op_goal 16,
  RQ_OP_START THEN RQ_NATIVE_TAC 774 THEN
  REWRITE_TAC[GSYM MULT_2] THEN RQ_PUT_TAC THEN
  MATCH_MP_TAC RQ_ATOM_REP THEN ASM_ARITH_TAC);;

let RQ_COPY_OP = prove
 (rq_op_goal 2,
  RQ_OP_START THEN RQ_NATIVE_TAC 453 THEN
  SUBGOAL_THEN `p+8*k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[RQ_VAL] THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 462 THEN RQ_PUT_TAC THEN
  MATCH_MP_TAC RQ_STACK_GET THEN ASM_REWRITE_TAC[rq_stacked;LENGTH] THEN ASM_ARITH_TAC);;

let RQ_ZERO = prove
 (`!v m l h a. rq_rep m l h v a /\ h <= 2 EXP 64
     ==> (val a = 0 <=> v = RQAtom 0)`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `v:rq_data` (cases "rq_data")) THEN
  REWRITE_TAC[RQ_DATA_INJ;RQ_DATA_DISTINCT] THENL
   [MESON_TAC[RQ_ATOM_VALUE;ARITH_RULE `2*n=0 <=> n=0`];
    MESON_TAC[RQ_TAG;rq_node;ARITH_RULE `~(ODD 0)`]]);;

let RQ_BRANCH_OP = prove
 (rq_op_goal 7,
  RQ_OP_START THEN RQ_NATIVE_TAC 538 THEN
  SUBGOAL_THEN `(val (rq_get m p) = 0 <=> v = RQAtom 0)` SUBST1_TAC THENL
   [MATCH_MP_TAC RQ_ZERO THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`l:num`;`h:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[COND_SWAP;GSYM COND_RAND] THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP RQ_NEXT_RUN) THEN
  ASM_REWRITE_TAC[rq_state;LENGTH;rq_stacked] THEN ASM_ARITH_TAC);;

let RQ_UNUSED_OP = prove (rq_op_goal 6,RQ_OP_START THEN RQ_BAD_TAC);;

let RQ_PAIR_OP = prove
 (rq_op_goal 5,
  RQ_OP_START THEN RQ_NATIVE_TAC 509 THEN REWRITE_TAC[GSYM rq_alloc] THEN
  let u = `rq_alloc m h (rq_get m p) (rq_get m (p+8))` in
  SUBGOAL_THEN (mk_comb(`rq_writes h (h+16) m`,u)) ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_ALLOC_FRAME THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`rq_writes l d m`,u)) ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`h:num`;`h+16`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> ASSUME_TAC (MATCH_MP RQ_NEXT_KEEP
    (CONJ th (ASSUME(mk_comb(`rq_writes l d m`,u)))))) THEN
  RQ_PUT_TAC THENL
   [ASM_REWRITE_TAC[EVEN_ADD;ARITH];
    MATCH_MP_TAC RQ_ALLOC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_STACK_KEEP THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC RQ_SAME THEN MAP_EVERY EXISTS_TAC [`h:num`;`h+16`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let RQ_TEST = prove
 (`!a:int64. val (word_and (word (val a MOD 256):byte) (word 1)) = 0 <=>
             ~ODD(val a)`,
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPECL [`v:byte`;`1`] VAL_WORD_AND_MASK_WORD) in
  let low = CONV_RULE NUM_REDUCE_CONV (SPECL [`m:num`;`2`;`128`] MOD_MOD) in
  REWRITE_TAC[mask;VAL_WORD;DIMINDEX_8;ARITH;MOD_MOD_REFL;low;NOT_ODD;EVEN_MOD]);;

let RQ_PROJ = prove
 (`!v m l h a. rq_rep m l h v a /\ h <= 2 EXP 64 /\ ODD(val a)
    ==> rq_rep m l h (rq_left v) (read (bytes64 (word_sub a (word 1))) m) /\
        rq_rep m l h (rq_right v) (read (bytes64 (word_add a (word 7))) m)`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `v:rq_data` (cases "rq_data")) THENL
   [MESON_TAC[RQ_TAG;rq_node];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_rep;rq_left;rq_right] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[WORD_SUB_ADD;GSYM WORD_ADD;GSYM rq_get;ARITH_RULE `(a+1)+7=a+8`]);;

let RQ_TAG_CASE ip =
  RQ_NATIVE_TAC ip THEN REWRITE_TAC[RQ_TEST] THEN COND_CASES_TAC THENL
   [RQ_BAD_TAC;RULE_ASSUM_TAC (REWRITE_RULE[NOT_CLAUSES])];;

let rq_projection op ip proj = prove
 (rq_op_goal op,
  RQ_OP_START THEN RQ_TAG_CASE ip THEN RQ_NATIVE_TAC (ip+4) THEN RQ_PUT_TAC THEN
  MATCH_MP_TAC proj THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_LEFT_OP = rq_projection 3 477 (CONJUNCT1(UNDISCH(SPEC_ALL RQ_PROJ)) |> DISCH_ALL |> GEN_ALL);;
let RQ_RIGHT_OP = rq_projection 4 493 (CONJUNCT2(UNDISCH(SPEC_ALL RQ_PROJ)) |> DISCH_ALL |> GEN_ALL);;

let RQ_NODE_REP = prove
 (`!v m l h a. rq_rep m l h v a /\ h <= 2 EXP 64
    ==> rq_rep m l h (rq_bool(rq_node v))
         (word_add (word_and a (word 1)) (word_and a (word 1)))`,
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPECL [`a:int64`;`1`] VAL_WORD_AND_MASK_WORD) in
  let eq = TRANS (SYM(ISPEC `word_and (a:int64) (word 1)` WORD_VAL))
                  (AP_TERM `word:num->int64` mask) in
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o GSYM o MATCH_MP RQ_TAG) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[rq_bool;rq_rep;eq;GSYM WORD_ADD] THEN
  COND_CASES_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ODD_MOD]);RULE_ASSUM_TAC (REWRITE_RULE[NOT_ODD;EVEN_MOD])] THEN
  ASM_REWRITE_TAC[ARITH]);;

let RQ_NODE_OP = prove
 (rq_op_goal 8,
  RQ_OP_START THEN RQ_NATIVE_TAC 554 THEN RQ_PUT_TAC THEN
  MATCH_MP_TAC RQ_NODE_REP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_SCALAR = prove
 (`!v m l h a. rq_rep m l h v a /\ h <= 2 EXP 64 /\ ~ODD(val a)
    ==> 2*rq_nat v < 2 EXP 64 /\ a = word(2*rq_nat v)`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `v:rq_data` (cases "rq_data")) THENL
   [SIMP_TAC[rq_rep;rq_nat];MESON_TAC[RQ_TAG;rq_node]]);;

let RQ_AS_SCALAR v a =
  let th = SPECL [v;`m:int64->byte`;`l:num`;`h:num`;a] RQ_SCALAR in
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN STRIP_ASSUME_TAC];;

let RQ_UNARY_TAC ip =
  RQ_OP_START THEN RQ_TAG_CASE ip THEN RQ_AS_SCALAR `v:rq_data` `rq_get m p`;;
let RQ_BINARY_TAC ip =
  RQ_OP_START THEN RQ_TAG_CASE ip THEN RQ_TAG_CASE (ip+8) THEN
  RQ_AS_SCALAR `v:rq_data` `rq_get m p` THEN RQ_AS_SCALAR `w:rq_data` `rq_get m (p+8)`;;

let RQ_ADD_OP = prove
 (rq_op_goal 9,
  RQ_BINARY_TAC 569 THEN RQ_NATIVE_TAC 586 THEN COND_CASES_TAC THENL
   [RQ_BAD_TAC;ALL_TAC] THEN RQ_NATIVE_TAC 595 THEN RQ_PUT_TAC THEN
  REWRITE_TAC[rq_rep;LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC);;

let RQ_SUB_OP = prove
 (rq_op_goal 10,
  RQ_BINARY_TAC 607 THEN RQ_NATIVE_TAC 624 THEN RQ_PUT_TAC THEN
  REWRITE_TAC[rq_rep] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `rq_nat v - rq_nat w = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC;REWRITE_TAC[ARITH]];
    SUBGOAL_THEN `2*rq_nat w <= 2*rq_nat v` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[RQ_SUB;LEFT_SUB_DISTRIB] THEN ASM_ARITH_TAC]]);;

let RQ_LT_OP = prove
 (rq_op_goal 11,
  RQ_BINARY_TAC 645 THEN RQ_NATIVE_TAC 662 THEN RQ_PUT_TAC THEN
  REWRITE_TAC[rq_bool;rq_rep;ARITH_RULE `2*a < 2*b <=> a < b`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ARITH]);;

let RQ_SCALE_OP = prove
 (rq_op_goal 13,
  RQ_UNARY_TAC 699 THEN RQ_NATIVE_TAC 707 THEN REWRITE_TAC[VAL_WORD_USHR] THEN
  ASM_SIMP_TAC[RQ_VAL;DIV_EQ_0;ARITH_RULE `~(2 EXP 59 = 0)`] THEN
  COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN RQ_NATIVE_TAC 720 THEN RQ_PUT_TAC THEN
  REWRITE_TAC[WORD_SHL_WORD;rq_rep;ARITH_RULE `2 EXP 5 * 2 * a = 2 * 32 * a`] THEN
  ASM_ARITH_TAC);;

let RQ_FITS_OP = prove
 (rq_op_goal 14,
  RQ_UNARY_TAC 732 THEN RQ_NATIVE_TAC 740 THEN RQ_PUT_TAC THEN
  SUBGOAL_THEN `rq_nat v < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[rq_bool;rq_rep;ARITH]]);;

let RQ_CHAR_MASK = prove
 (`!n. 2*n < 2 EXP 64 ==>
    word_and (word(2*n):int64) (word 510) = word(2*(n MOD 256))`,
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPECL [`x:int64`;`9`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
  let m = CONV_RULE NUM_REDUCE_CONV (SPECL [`2`;`n:num`;`256`] MOD_MULT2) in
  GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `word_and (word(2*n):int64) (word 511)` THEN CONJ_TAC THENL
   [POP_ASSUM_LIST (K ALL_TAC) THEN REWRITE_TAC[MULT_2;WORD_ADD] THEN SPEC_TAC(`word n:int64`,`a:int64`) THEN BITBLAST_TAC;
    ASM_SIMP_TAC[mask;RQ_VAL;m]]);;

let RQ_CHAR_OP = prove
 (rq_op_goal 15,
  RQ_UNARY_TAC 752 THEN RQ_NATIVE_TAC 760 THEN RQ_PUT_TAC THEN
  ASM_SIMP_TAC[rq_rep;RQ_CHAR_MASK] THEN
  MP_TAC(SPECL [`rq_nat v`;`256`] MOD_LT_EQ) THEN ARITH_TAC);;

let RQ_UNSHIFT = prove
 (`!n. 2*n < 2 EXP 64 ==> word_ushr (word(2*n):int64) 1 = word n`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_USHR;RQ_VAL;EXP_1;DIV_MULT;ARITH]);;

let RQ_RETURN_OP = prove
 (rq_op_goal 17,
  RQ_OP_START THEN RQ_TAG_CASE 792 THEN
  RQ_AS_SCALAR `w:rq_data` `rq_get m (p+8)` THEN RQ_NATIVE_TAC 801 THEN
  SUBGOAL_THEN `p+(8*k+8) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[RQ_VAL] THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`k:num`;`vs:rq_data list`;`m:int64->byte`;`l:num`;`h:num`;
                `(p+8)+8`] RQ_STACK_DROP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  RQ_NATIVE_TAC 815 THEN ASM_SIMP_TAC[RQ_UNSHIFT] THEN RQ_PUT_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `(p+8*k+8)+8=((p+8)+8)+8*k`]);;
