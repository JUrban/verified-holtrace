(* The call carries a statement, three axiom descriptors and a list
   of required declarations. The subtype keeps the well-formedness
   obligations at the point where a client specifies its target. *)
needs "../../proof/plain_fermat.ml";;

let ht_task_valid = new_definition
 `ht_task_valid (g,xs,ds:ht_entry list) <=>
    ht_wt g /\ typeof g = Bool /\ ht_closed_rhs g /\
    LENGTH xs = 3 /\ ALL (\p. ht_wt p /\ typeof p = Bool /\ ht_closed_rhs p) xs /\
    LENGTH ds < 2 EXP 64`;;

let ht_task_bij = new_type_definition "ht_task" ("ht_task_make","ht_task_data")
 (prove (`?q. ht_task_valid q`,
   EXISTS_TAC `ht_flt_goal,[ht_flt_goal;ht_flt_goal;ht_flt_goal],[]:ht_entry list` THEN
   REWRITE_TAC[ht_task_valid;ALL;LENGTH;HT_FLT_GOAL;ARITH]));;

let ht_task_goal = new_definition `ht_task_goal job = FST(ht_task_data job)`;;
let ht_task_axioms = new_definition `ht_task_axioms job = FST(SND(ht_task_data job))`;;
let ht_task_plan = new_definition `ht_task_plan job = SND(SND(ht_task_data job))`;;
let ht_task_policy = new_definition `ht_task_policy job p <=> MEM p (ht_task_axioms job)`;;

let HT_TASK_DATA = prove
 (`!g xs ds. ht_task_valid (g,xs,ds) ==>
    ht_task_goal (ht_task_make(g,xs,ds)) = g /\
    ht_task_axioms (ht_task_make(g,xs,ds)) = xs /\
    ht_task_plan (ht_task_make(g,xs,ds)) = ds`,
  REWRITE_TAC[ht_task_goal;ht_task_axioms;ht_task_plan;CONJUNCT2 ht_task_bij] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FST;SND]);;

let HT_TASK_VALID = prove
 (`!job. ht_task_valid (ht_task_goal job,ht_task_axioms job,ht_task_plan job)`,
  REWRITE_TAC[ht_task_goal;ht_task_axioms;ht_task_plan;PAIR;CONJUNCT2 ht_task_bij;
              CONJUNCT1 ht_task_bij]);;

let HT_TASK_FIELDS = REWRITE_RULE[ht_task_valid] (SPEC `job:ht_task` HT_TASK_VALID);;

let ht_fermat_task = new_definition
 `ht_fermat_task = ht_task_make(ht_flt_goal,ht_flt_axioms,ht_flt_plan)`;;

let HT_FERMAT_TASK = prove
 (`ht_task_goal ht_fermat_task = ht_flt_goal /\
   ht_task_axioms ht_fermat_task = ht_flt_axioms /\
   ht_task_plan ht_fermat_task = ht_flt_plan`,
  REWRITE_TAC[ht_fermat_task] THEN MATCH_MP_TAC HT_TASK_DATA THEN
  REWRITE_TAC[ht_task_valid;HT_FLT_GOAL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_flt_axioms;LENGTH;ARITH];
    MP_TAC(REWRITE_RULE[GSYM ALL_MEM] HT_FLT_AXIOMS) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    REWRITE_TAC[ht_flt_plan;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

let HT_FERMAT_POLICY = prove
 (`ht_task_policy ht_fermat_task = ht_flt_policy`,
  REWRITE_TAC[FUN_EQ_THM;ht_task_policy;HT_FERMAT_TASK;ht_flt_policy]);;

(* Intermediate lemmas share one schematic task. Generalize it before
   checking closure, and check exported call theorems directly. *)
let ht_task_close th =
  if vfree_in `job:ht_task` (concl th) then GEN `job:ht_task` th else th;;
