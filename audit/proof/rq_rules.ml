(* Inference rules for the compiler. Every emitted instruction consumes
   the corresponding fact about the concrete program. *)
needs "../../proof/rq_vm.ml";;

let rq_flow_inst op s =
  REWRITE_RULE[rq_step;ARITH;LET_DEF;LET_END_DEF;FST;SND;HD;TL;rq_nat]
   (SPECL [`c:num->num#num#num`;`h:num`;`i:num`;s;mk_small_numeral op;
           `k:num`;`j:num`] RQ_FLOW_STEP);;

let rq_unary op = rq_flow_inst op `CONS (a:rq_data) s`;;
let rq_binary op = rq_flow_inst op `CONS (a:rq_data) (CONS b s)`;;
let rq_numeric op = rq_flow_inst op `CONS (RQAtom m) (CONS (RQAtom n) s)`;;
let RQ_PUSH = rq_flow_inst 1 `s:rq_data list`;;
let RQ_COPY = rq_flow_inst 2 `s:rq_data list`;;
let RQ_LEFT = rq_unary 3;;
let RQ_RIGHT = rq_unary 4;;
let RQ_PAIR = rq_binary 5;;
let RQ_DROP = rq_unary 6;;
let RQ_IF = REWRITE_RULE[prove
  (`!b j k:num. (if rq_bool b = RQAtom 0 then j else k) = (if b then k else j)`,
   REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
   REWRITE_TAC[rq_bool;RQ_DATA_INJ;ARITH])]
  (INST [`rq_bool b`,`a:rq_data`] (rq_unary 7));;
let RQ_NODE = rq_unary 8;;
let RQ_PLUS = rq_numeric 9;;
let RQ_MINUS = rq_numeric 10;;
let RQ_LT = rq_numeric 11;;
let RQ_EQ = rq_binary 12;;
let rq_atomop op = rq_flow_inst op `CONS (RQAtom m) s`;;
let RQ_SHIFT = rq_atomop 13;;
let RQ_FITS = rq_atomop 14;;
let RQ_CHAR = rq_atomop 15;;
let RQ_RETURN = rq_flow_inst 17 `CONS (a:rq_data) (CONS (RQAtom r) s)`;;

let RQ_CHOOSE = prove
 (`!c h i a b s t f j.
    c i = (7,a,b) ==>
    rq_flow c h a s j t ==> rq_flow c h b s j f ==>
    !p. rq_flow c h i (CONS (rq_bool p) s) j (if p then t else f)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN GEN_TAC THEN
  MP_TAC (INST [`p:bool`,`b:bool`;`a:num`,`k:num`;`b:num`,`j:num`] RQ_IF) THEN
  BOOL_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_MESON_TAC[RQ_FLOW_TRANS]);;

let RQ_EL_ZERO = prove
 (`!x xs:rq_data list. EL 0 (CONS x xs) = x`,
  REWRITE_TAC[EL;HD]);;

let RQ_EL_STEP = prove
 (`!n m x xs:rq_data list. SUC n = m ==> EL m (CONS x xs) = EL n xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL;TL]);;

let RQ_DROP_STEP = prove
 (`!n m x xs:rq_data list. SUC n = m ==> rq_drop m (CONS x xs) = rq_drop n xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rq_drop;TL]);;

let RQ_EL_RETURN = prove
 (`!c h i j r args s v.
    c i = (17,LENGTH args,j) ==>
    rq_flow c h i (CONS v (CONS (RQAtom r) (APPEND args s))) r (CONS v s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (INST [`LENGTH (args:rq_data list)`,`k:num`;`v:rq_data`,`a:rq_data`;
                `APPEND (args:rq_data list) s`,`s:rq_data list`] RQ_RETURN) THEN
  ASM_REWRITE_TAC[RQ_DROP_APPEND]);;

let RQ_STOP = prove
 (`!c n pc v s z. c pc = (0,0,0) /\ rq_runs c n pc (CONS v s) z ==> v = z`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[rq_runs] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[FST;HD]);;

let RQ_MAIN = prove
 (`!c entry stop args v n z.
    c stop = (0,0,0) /\ rq_proc c n entry args v /\
    rq_runs c n entry (CONS (RQAtom stop) args) z ==> z = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_proc;rq_flow] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`stop:num`;`[]:rq_data list`;`n:num`;`z:rq_data`]) THEN
  ASM_REWRITE_TAC[APPEND_NIL;LE_REFL] THEN ASM_MESON_TAC[RQ_STOP]);;
