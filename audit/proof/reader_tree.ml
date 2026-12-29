(* Skew binary random access lists. A forest is newest first. Equal
   leading weights can be joined in constant time, with the new
   element at the root and the child weight cached in the node. *)
needs "../../proof/rq_data.ml";;

let ht_branch_INDUCT,ht_branch_RECURSION = define_type
  "ht_branch = HSingle A | HJoin A num ht_branch ht_branch";;

let rq_branch = new_recursive_definition ht_branch_RECURSION
 `(rq_branch (e:A->rq_data) (HSingle x) = RQPair (RQAtom 0) (e x)) /\
  (rq_branch e (HJoin x w l r) = RQPair (RQAtom 1)
    (RQPair (e x) (RQPair (RQAtom w) (RQPair (rq_branch e l) (rq_branch e r)))))`;;

let RQ_BRANCH_EQ = prove
 (`!e:A->rq_data. (!x y. e x = e y <=> x = y) ==>
                   !l m. rq_branch e l = rq_branch e m <=> l = m`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_branch_INDUCT THEN
  REPEAT (GEN_TAC ORELSE CONJ_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  W (fun (_,g) -> STRUCT_CASES_TAC (ISPEC (rand(rhs g)) (cases "ht_branch"))) THEN
  ASM_REWRITE_TAC[rq_branch;RQ_DATA_INJ;injectivity "ht_branch";distinctness "ht_branch";ARITH]);;
