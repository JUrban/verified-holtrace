(* The request machine. Registers pc and fuel are separate from the
   operand stack. A call pushes its return address above its arguments.
   Only successful computations matter here. A bounded implementation
   may reject earlier, including on an invalid projection or overflow. *)

let rq_data_INDUCT,rq_data_RECURSION = define_type
  "rq_data = RQAtom num | RQPair rq_data rq_data";;

let RQ_DATA_INJ = injectivity "rq_data";;
let RQ_DATA_DISTINCT = distinctness "rq_data";;

let rq_nat = new_recursive_definition rq_data_RECURSION
 `(rq_nat (RQAtom n) = n) /\
  (rq_nat (RQPair x y) = 0)`;;

let rq_left = new_recursive_definition rq_data_RECURSION
 `(rq_left (RQAtom n) = RQAtom 0) /\
  (rq_left (RQPair x y) = x)`;;

let rq_right = new_recursive_definition rq_data_RECURSION
 `(rq_right (RQAtom n) = RQAtom 0) /\
  (rq_right (RQPair x y) = y)`;;

let rq_node = new_recursive_definition rq_data_RECURSION
 `(rq_node (RQAtom n) <=> F) /\
  (rq_node (RQPair x y) <=> T)`;;

let rq_bool = new_definition
 `rq_bool b = RQAtom (if b then 1 else 0)`;;

let rq_drop = new_recursive_definition num_RECURSION
 `(rq_drop 0 (s:A list) = s) /\
  (rq_drop (SUC n) s = rq_drop n (TL s))`;;

let RQ_DROP_APPEND = prove
 (`!xs ys:A list. rq_drop (LENGTH xs) (APPEND xs ys) = ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;rq_drop;TL]);;

(* A word encodes an opcode, an operand and a successor. For a conditional
   the operand is the true address. For a call it is the callee address.
   In a binary operation the left argument is on top. *)
let rq_step = new_definition
 `rq_step (op:num,k:num,j:num) (s:rq_data list) =
    let a = HD s and t = TL s in
    let b = HD t and u = TL t in
    if op = 1 then (j,CONS (RQAtom k) s) else
    if op = 2 then (j,CONS (EL k s) s) else
    if op = 3 then (j,CONS (rq_left a) t) else
    if op = 4 then (j,CONS (rq_right a) t) else
    if op = 5 then (j,CONS (RQPair a b) u) else
    if op = 6 then (j,CONS a (rq_drop k t)) else
    if op = 7 then ((if a = RQAtom 0 then j else k),t) else
    if op = 8 then (j,CONS (rq_bool (rq_node a)) t) else
    if op = 9 then (j,CONS (RQAtom (rq_nat a + rq_nat b)) u) else
    if op = 10 then (j,CONS (RQAtom (rq_nat a - rq_nat b)) u) else
    if op = 11 then (j,CONS (rq_bool (rq_nat a < rq_nat b)) u) else
    if op = 12 then (j,CONS (rq_bool (a = b)) u) else
    if op = 13 then (j,CONS (RQAtom (32 * rq_nat a)) t) else
    if op = 14 then (j,CONS (rq_bool (rq_nat a < 2 EXP 64)) t) else
    if op = 15 then (j,CONS (RQAtom (rq_nat a MOD 256)) t) else
    if op = 16 then (k,CONS (RQAtom j) s) else
    if op = 17 then (rq_nat b,CONS a (rq_drop k u)) else
    (j,s)`;;

(* 0 stops with the top value. No success is possible on an unknown
   instruction or when the budget is exhausted. *)
let rq_runs = new_recursive_definition num_RECURSION
 `(rq_runs code 0 pc s v <=> F) /\
  (rq_runs code (SUC n) pc s v <=>
    if FST(code pc) = 0 then HD s = v else
    FST(code pc) <= 17 /\
    rq_runs code n (FST(rq_step (code pc) s)) (SND(rq_step (code pc) s)) v)`;;

(* The refinement order allows a subcomputation to reject. Whenever
   execution succeeds it must pass through the stated continuation
   with the right stack. h bounds the incoming execution budget. *)
let rq_flow = new_definition
 `rq_flow (code:num->num#num#num) h pc s j t <=>
    !n v. n <= h /\ rq_runs code n pc s v
          ==> ?m. m <= n /\ rq_runs code m j t v`;;

let rq_proc = new_definition
 `rq_proc code h pc args result <=>
    !j s. rq_flow code h pc (CONS (RQAtom j) (APPEND args s))
                        j (CONS result s)`;;

let RQ_FLOW_REFL = prove
 (`!c h i s. rq_flow c h i s i s`,
  REWRITE_TAC[rq_flow] THEN MESON_TAC[LE_REFL]);;

let RQ_FLOW_TRANS = prove
 (`!c h i s j t k u.
     rq_flow c h i s j t ==> rq_flow c h j t k u ==> rq_flow c h i s k u`,
  REWRITE_TAC[rq_flow] THEN MESON_TAC[LE_TRANS]);;

let RQ_FLOW_STEP = prove
 (`!c h i s op a j. c i = (op,a,j) /\ ~(op = 0)
    ==> rq_flow c h i s (FST(rq_step (op,a,j) s)) (SND(rq_step (op,a,j) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rq_flow] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[rq_runs;FST] THEN
  MESON_TAC[ARITH_RULE `n <= SUC n`]);;

let RQ_PROC_ZERO = prove
 (`!c i xs v. rq_proc c 0 i xs v`,
  REWRITE_TAC[rq_proc;rq_flow;LE] THEN MESON_TAC[rq_runs]);;

(* The call instruction consumes one unit, even on a recursive call.
   This permits simultaneous certification of all the procedures. *)
let RQ_FLOW_CALL = prove
 (`!c h i k j xs v s.
    c i = (16,k,j) ==> rq_proc c h k xs v ==>
    rq_flow c (SUC h) i (APPEND xs s) j (CONS v s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_proc] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o SPECL [`j:num`;`s:rq_data list`]) THEN
  REWRITE_TAC[rq_flow] THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[rq_runs;rq_step;LET_DEF;LET_END_DEF;FST;SND;ARITH;LE_SUC] THEN
  ASM_MESON_TAC[ARITH_RULE `m <= n ==> m <= SUC n`]);;
