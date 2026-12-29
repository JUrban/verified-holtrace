(* The exact path through the native dispatch comparisons, including
   rejection of unused and out-of-range opcodes. *)
needs "../../proof/rq_compare.ml";;

let rq_target = new_definition
 `rq_target op =
    if op = 0 then 417 else if op = 1 then 437 else if op = 2 then 453 else
    if op = 3 then 477 else if op = 4 then 493 else if op = 5 then 509 else
    if op = 7 then 538 else if op = 8 then 554 else if op = 9 then 569 else
    if op = 10 then 607 else if op = 11 then 645 else if op = 12 then 691 else
    if op = 13 then 699 else if op = 14 then 732 else if op = 15 then 752 else
    if op = 16 then 774 else if op = 17 then 792 else 412`;;

let RQ_DISPATCH = prove
 (`!pc op z stk m e t n h p i k a b y post.
    op < 65536 /\
    rq_at pc (word(pc+rq_target op)) z stk m e t n h p i k a b (word op) y post
    ==> rq_at pc (word(pc+242)) z stk m e t n h p i k a b (word op) y post`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `val(word op:int64) = op` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_VAL THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[rq_target] THEN
  let step j =
    let op = if j < 6 then j else j+1 in
    let eq = mk_eq(`op:num`,mk_small_numeral op) in
    DISCH_TAC THEN MATCH_MP_TAC(RQ_BLOCK (242+10*j)) THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM (fun th -> if fst(dest_const(fst(strip_comb(concl th)))) <> "rq_at" then failwith "rq_at" else MP_TAC th) THEN ASM_REWRITE_TAC[ARITH_EQ];
      FIRST_X_ASSUM (fun th ->
        if fst(dest_const(fst(strip_comb(concl th)))) <> "rq_at" then failwith "rq_at"
        else MP_TAC (REWRITE_RULE[ASSUME(mk_neg eq)] th))] in
  MAP_EVERY step (0--16) THEN REWRITE_TAC[]);;

let RQ_RESULT = prove
 (`!v m l h a. rq_rep m l h v a /\ h <= 2 EXP 64 /\ ODD(val a) /\
      ~ODD(val(read (bytes64 (word_sub a (word 1))) m))
    ==> ?u y. v = RQPair (RQAtom u) y /\ 2*u < 2 EXP 64 /\
              read (bytes64 (word_sub a (word 1))) m = word(2*u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rq_node v /\ ~rq_node (rq_left v) /\
     rq_rep m l h (rq_left v) (read (bytes64 (word_sub a (word 1))) m)` MP_TAC THENL
   [ASM_MESON_TAC[RQ_PROJ;RQ_TAG];ALL_TAC] THEN
  SPEC_TAC (`v:rq_data`,`v:rq_data`) THEN GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `v':rq_data` (cases "rq_data")) THEN
  REWRITE_TAC[rq_node;rq_left] THEN
  STRUCT_CASES_TAC (ISPEC `a0:rq_data` (cases "rq_data")) THEN
  REWRITE_TAC[rq_node;rq_rep] THEN MESON_TAC[]);;

let RQ_HALT_OP = prove
 (`!pc z stk l d t m n h p i k v a b x y post.
    rq_guard pc z stk l d m post /\ h <= d /\ rq_rep m l h v a /\
    (!u w. v = RQPair (RQAtom u) w /\ 2*u < 2 EXP 64
           ==> rq_finish pc z stk m (word(u+1)) post)
    ==> rq_at pc (word(pc+417)) z stk m (word d) t n (word h) p i k a b x y post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  RQ_TAG_CASE 417 THEN RQ_TAG_CASE 421 THEN
  MP_TAC (SPECL [`v:rq_data`;`m:int64->byte`;`l:num`;`h:num`;`a:int64`] RQ_RESULT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `w:rq_data` STRIP_ASSUME_TAC)) THEN
  RQ_NATIVE_TAC 429 THEN ASM_SIMP_TAC[RQ_UNSHIFT;GSYM WORD_ADD] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`u:num`;`w:rq_data`]) THEN
  ASM_REWRITE_TAC[rq_finish] THEN DISCH_THEN MATCH_ACCEPT_TAC);;

let RQ_OPERATION = prove
 (`!pc op z stk l d t m n h p k j v w vs x y post.
    rq_guard pc z stk l d m post /\
    rq_state l d m h p (CONS v (CONS w vs)) /\
    h+16 <= p /\ k < 65536 /\ j < 65536 /\
    (op = 0 ==> !u r. v = RQPair (RQAtom u) r /\ 2*u < 2 EXP 64
                        ==> rq_finish pc z stk m (word(u+1)) post) /\
    (~(op = 0) /\ op <= 17 ==>
      rq_next pc z stk l d t m n
        (FST(rq_step (op,k,j) (CONS v (CONS w vs))))
        (SND(rq_step (op,k,j) (CONS v (CONS w vs)))) post)
    ==> rq_at pc (word(pc+rq_target op)) z stk m (word d) t (word n)
             (word h) (word p) (word j) (word k)
             (rq_get m p) (rq_get m (p+8)) x y post`,
  let run th = MATCH_MP_TAC th THEN MAP_EVERY EXISTS_TAC
    [`l:num`;`v:rq_data`;`w:rq_data`;`vs:rq_data list`] THEN ASM_REWRITE_TAC[ARITH] in
  let rec arms j = function
    | [] -> REWRITE_TAC[rq_target] THEN ASM_REWRITE_TAC[] THEN RQ_BAD_TAC
    | th::tail ->
       ASM_CASES_TAC (mk_eq(`op:num`,mk_small_numeral j)) THENL
        [POP_ASSUM SUBST_ALL_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE[ARITH;rq_step;LET_DEF;LET_END_DEF;HD;TL;FST;SND]) THEN
         REWRITE_TAC[rq_target;ARITH] THEN run th;arms (j+1) tail] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `op = 0` THENL
   [ASM_REWRITE_TAC[rq_target] THEN MATCH_MP_TAC RQ_HALT_OP THEN
    MAP_EVERY EXISTS_TAC [`l:num`;`v:rq_data`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_state;LENGTH;rq_stacked] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_state")) THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    arms 1 [RQ_PUSH_OP;RQ_COPY_OP;RQ_LEFT_OP;RQ_RIGHT_OP;RQ_PAIR_OP;RQ_UNUSED_OP;
      RQ_BRANCH_OP;RQ_NODE_OP;RQ_ADD_OP;RQ_SUB_OP;RQ_LT_OP;RQ_EQUAL_OP;RQ_SCALE_OP;
      RQ_FITS_OP;RQ_CHAR_OP;RQ_CALL_OP;RQ_RETURN_OP]]);;
