(* Induction measures for the declaration traversals. They
   count the unfolded work, not the number of records in the store.
   These lemmas do not change the v4 machine code. *)
needs "x86/proofs/base.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/seal_logic.ml";;

let ht_type_work = new_recursive_definition type_RECURSION
 `(ht_type_work Bool = 1) /\
  (ht_type_work Ind = 1) /\
  (ht_type_work (Tyvar x) = 1) /\
  (ht_type_work (Fun a b) = 1 + ht_type_work a + ht_type_work b)`;;

let HT_TYPE_WORK_POS = prove
 (`!ty. 0 < ht_type_work ty`,
  MATCH_MP_TAC type_INDUCT THEN REWRITE_TAC[ht_type_work] THEN ARITH_TAC);;

let ht_term_work = new_recursive_definition term_RECURSION
 `(ht_term_work (Var n ty) = 1 + ht_type_work ty) /\
  (ht_term_work (Equal ty) = 1 + ht_type_work ty) /\
  (ht_term_work (Select ty) = 1 + ht_type_work ty) /\
  (ht_term_work (Comb f x) = 1 + ht_term_work f + ht_term_work x) /\
  (ht_term_work (Abs n ty t) = 3 + ht_type_work ty + ht_term_work t)`;;

let ht_job_work = new_recursive_definition ht_seal_job_RECURSION
 `(ht_job_work (HInspect tm) = ht_term_work tm) /\
  (ht_job_work (HCover ty) = ht_type_work ty) /\
  (ht_job_work (HGather ty) = ht_type_work ty) /\
  (ht_job_work (HScope v) = 1)`;;

let ht_jobs_work = new_recursive_definition list_RECURSION
 `(ht_jobs_work [] = 0) /\
  (ht_jobs_work (CONS h t) = ht_job_work h + ht_jobs_work t)`;;

(* Abstract a step between visits. A stop needs no successor. Scope
   restoration costs a separate visit. The mention walk needs no scope
   restoration and visits both children of an abstraction as for Comb. *)
let ht_jobs_next = new_definition
 `ht_jobs_next next current <=>
    (?j js. current = CONS j js /\ next = js) \/
    (?a b js. current = CONS (HGather (Fun a b)) js /\
               next = CONS (HGather b) (CONS (HGather a) js)) \/
    (?a b js. current = CONS (HCover (Fun a b)) js /\
               next = CONS (HCover b) (CONS (HCover a) js)) \/
    (?tm ty js. current = CONS (HInspect tm) js /\
         ((?n. tm = Var n ty) \/ tm = Equal ty \/ tm = Select ty) /\
         next = CONS (HCover ty) js) \/
    (?f x js. current = CONS (HInspect (Comb f x)) js /\
               next = CONS (HInspect x) (CONS (HInspect f) js)) \/
    (?n ty t js. current = CONS (HInspect (Abs n ty t)) js /\
        (next = CONS (HInspect (Var n ty)) (CONS (HInspect t) (CONS (HScope (Var n ty)) js)) \/
         next = CONS (HInspect t) (CONS (HInspect (Var n ty)) js)))`;;

let HT_JOB_WORK_POS = prove
 (`!j. 0 < ht_job_work j`,
  MATCH_MP_TAC ht_seal_job_INDUCT THEN REWRITE_TAC[ht_job_work] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC term_INDUCT) THEN
  TRY (MATCH_MP_TAC type_INDUCT) THEN
  REWRITE_TAC[ht_term_work;ht_type_work] THEN ARITH_TAC);;

let HT_JOBS_DECREASE = prove
 (`!next current. ht_jobs_next next current
                  ==> ht_jobs_work next < ht_jobs_work current`,
  REWRITE_TAC[ht_jobs_next] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_jobs_work;ht_job_work;ht_term_work;ht_type_work] THEN
  MP_TAC(SPEC `j:ht_seal_job` HT_JOB_WORK_POS) THEN ARITH_TAC);;

let HT_JOBS_WF = prove
 (`WF ht_jobs_next`,
  MATCH_MP_TAC WF_SUBSET THEN EXISTS_TAC `MEASURE ht_jobs_work` THEN
  REWRITE_TAC[WF_MEASURE;MEASURE;HT_JOBS_DECREASE]);;

(* Scheme stores pending pairs in the opposite order, with the current
   pair at the end. The second component is the pattern. *)
let ht_scheme_work = new_recursive_definition list_RECURSION
 `(ht_scheme_work [] = 0) /\
  (ht_scheme_work (CONS h t) =
       ht_type_work (SND (h:type#type)) + ht_scheme_work t)`;;

let HT_SCHEME_WORK_APPEND = prove
 (`!p q. ht_scheme_work (APPEND p q) = ht_scheme_work p + ht_scheme_work q`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;ht_scheme_work;ADD_CLAUSES;ADD_ASSOC]);;

let ht_scheme_next = new_definition
 `ht_scheme_next next current <=>
    (?p a b. current = APPEND p [(a,b)] /\ next = p) \/
    (?p a b c d. current = APPEND p [(Fun a b,Fun c d)] /\
       (next = APPEND p [(a,c);(b,d)] \/ next = APPEND p [(b,d);(a,c)]))`;;

let HT_SCHEME_DECREASE = prove
 (`!next current. ht_scheme_next next current
                  ==> ht_scheme_work next < ht_scheme_work current`,
  REWRITE_TAC[ht_scheme_next] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HT_SCHEME_WORK_APPEND;ht_scheme_work;SND;ht_type_work] THEN
  MP_TAC(REWRITE_RULE[ht_job_work] (SPEC `HCover b` HT_JOB_WORK_POS)) THEN ARITH_TAC);;

let HT_SCHEME_WF = prove
 (`WF ht_scheme_next`,
  MATCH_MP_TAC WF_SUBSET THEN EXISTS_TAC `MEASURE ht_scheme_work` THEN
  REWRITE_TAC[WF_MEASURE;MEASURE;HT_SCHEME_DECREASE]);;
