(* Total archive interpretation. Even arbitrary ill-shaped forests
   satisfy the list laws used by the reader. Executions start empty. *)
needs "../../proof/request_theorems.ml";;
needs "../../proof/reader_tree.ml";;

let ht_branch_at = new_recursive_definition ht_branch_RECURSION
 `(ht_branch_at (HSingle (x:A)) i = x) /\
  (ht_branch_at (HJoin x w l r) i =
     if i = 0 then x else if i <= w then ht_branch_at l (i-1)
     else ht_branch_at r (i-1-w))`;;

let ht_blocks = new_recursive_definition list_RECURSION
 `(ht_blocks [] i = HD ([]:A list)) /\
  (ht_blocks (CONS b bs) i =
     if i < FST b then ht_branch_at (SND b) i else ht_blocks bs (i - FST b))`;;

let ht_block_at = new_definition
 `ht_block_at ((n:num),bs) i = (ht_blocks bs i:A)`;;

let ht_push_slot = new_definition
 `ht_push_slot (x:A) (n,bs) =
    (n+1,if ~(bs = []) /\ ~(TL bs = []) /\ FST(HD bs) = FST(HD(TL bs))
         then CONS (1 + FST(HD bs) + FST(HD bs),
                    HJoin x (FST(HD bs)) (SND(HD bs)) (SND(HD(TL bs)))) (TL(TL bs))
         else CONS (1,HSingle x) bs)`;;

let ht_unblock = new_definition
 `ht_unblock (a:num#(num#A ht_branch)list) = list_of_seq (ht_block_at a) (FST a)`;;

let HT_UNBLOCK_LENGTH = prove
 (`!a:num#(num#A ht_branch)list. LENGTH (ht_unblock a) = FST a`,
  REWRITE_TAC[ht_unblock;LENGTH_LIST_OF_SEQ]);;

let HT_UNBLOCK_EL = prove
 (`!a:num#(num#A ht_branch)list i. EL i (ht_unblock a) =
      if i < FST a then ht_block_at a i else EL (i - FST a) []`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[ht_unblock;EL_LIST_OF_SEQ];
    MP_TAC (ISPECL [`i:num`;`ht_unblock (a:num#(num#A ht_branch)list)`;`[]:A list`]
      EL_APPEND) THEN ASM_REWRITE_TAC[APPEND_NIL;HT_UNBLOCK_LENGTH]]);;

let HT_UNBLOCK_EMPTY = prove
 (`ht_unblock (0,[]: (num#A ht_branch)list) = []`,
  REWRITE_TAC[ht_unblock;FST;list_of_seq]);;

let HT_BLOCK_PUSH = prove
 (`!x:A a i. ht_block_at (ht_push_slot x a) i =
             if i = 0 then x else ht_block_at a (i - 1)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_push_slot;ht_block_at] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL;HD;TL;ht_blocks;FST;SND;ht_branch_at] THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`];ALL_TAC] THEN
  SPEC_TAC (`t:(num#A ht_branch)list`,`t:(num#A ht_branch)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL;HD;TL;ht_blocks;FST;SND;ht_branch_at] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN
    ASM_REWRITE_TAC[ht_blocks;FST;SND;ht_branch_at] THEN TRY ASM_ARITH_TAC) THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let HT_UNBLOCK_PUSH = prove
 (`!x:A a. ht_unblock (ht_push_slot x a) = CONS x (ht_unblock a)`,
  SUBGOAL_THEN `!x:A a. FST (ht_push_slot x a) = FST a + 1` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_push_slot;FST];ALL_TAC] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  ASM_REWRITE_TAC[HT_UNBLOCK_LENGTH;LENGTH;ADD1;EL_CONS;HT_UNBLOCK_EL;HT_BLOCK_PUSH] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC));;

let ht_flat_state = new_definition
 `ht_flat_state ((ds:ht_entry list),tys,tms,db,(names:(num list)list),(req:ht_request)) =
    (ds,(ht_unblock tys:type list),(ht_unblock tms:term list),
        (ht_unblock db:(term list#term)list),names,req)`;;

let ht_block_record = new_definition
 `ht_block_record policy line (ds,tys,tms,db,(names:(num list)list),req) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds (ht_unblock tys) line) (\ty.
        if ht_type_ok (ht_arity ds) ty then SOME(ds,ht_push_slot ty tys,tms,db,names,req) else NONE)
    else if ht_kind line = 2 then
      ht_bind (ht_full_term (ht_unblock tys) (ht_unblock tms) line) (\tm.
        if ht_wt tm /\ ht_in_language ds tm then SOME(ds,tys,ht_push_slot tm tms,db,names,req)
        else NONE)
    else if ht_kind line = 3 then
      ht_bind (ht_read_claim (ht_unblock tms) line) (\hp.
        if ALL (ht_in_language ds) (CONS (SND hp) (FST hp)) /\
           ht_full_claim policy ds (ht_unblock db) req (FST hp) (SND hp)
        then SOME(ds,tys,tms,ht_push_slot hp db,names,HIdle) else NONE)
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH (ht_unblock db)) names line)
        (\name. SOME(ds,tys,tms,db,CONS name names,req))
    else if ~ht_full_replaceable req then NONE
    else if HD line = 67 then
      ht_bind (ht_full_define (ht_unblock tms) (TL line)) (ht_full_install ds tys tms db names)
    else if HD line = 65 then
      ht_bind (ht_full_subset ds (ht_unblock tys) (ht_unblock tms) (LENGTH (ht_unblock db)) (TL line)) (\q.
        if ht_subset_test ds (ht_unblock db) (SND q) (FST q)
        then ht_full_install ds tys tms db names (FST q) else NONE)
    else if HD line = 68 then
      ht_bind (ht_full_companion ds (TL line)) (\d.
        SOME(ds,tys,tms,db,names,HIntroduce d (HD (TL (ht_entry_facts d)))))
    else if HD line = 88 then
      ht_bind (ht_full_axiom (ht_unblock tms) (TL line)) (\p.
        if policy p then SOME(ds,tys,tms,db,names,HPostulate p) else NONE)
    else ht_bind (ht_read_inference (ht_unblock tys) (ht_unblock tms) (LENGTH (ht_unblock db)) line)
        (\r. if ht_admissible ds r then SOME(ds,tys,tms,db,names,HOrdinary r) else NONE)`;;

let HT_BIND_BRANCH = prove
 (`!p (x:A option) y (f:A->B option).
    ht_bind (if p then x else y) f = (if p then ht_bind x f else ht_bind y f)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let HT_BLOCK_RECORD = prove
 (`!policy line st f.
      ht_bind (ht_full_record policy line (ht_flat_state st)) f =
      ht_bind (ht_block_record policy line st) (\s. (f (ht_flat_state s):A option))`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_flat_state;ht_full_record;ht_block_record;
    HT_BIND_BRANCH;HT_BIND_ASSOC;ht_bind;ht_full_install;HT_UNBLOCK_PUSH]);;

let ht_block_fold = new_definition
 `ht_block_fold ls st = ht_spec_fold ls (ht_flat_state st)`;;

let HT_BLOCK_END = prove
 (`!ds tys tms db names req.
    ht_block_fold [] (ds,tys,tms,db,names,req) =
    if ht_unpublish req = HIdle then SOME(ds,[]) else NONE`,
  REWRITE_TAC[ht_block_fold;ht_spec_fold;ht_flat_state;ht_spec_end]);;

let HT_BLOCK_STEP = prove
 (`!line lines ds tys tms db names req.
    ht_block_fold (CONS line lines) (ds,tys,tms,db,names,req) =
      ht_bind (ht_block_record (\p. T) line
               (ht_before_record line (ds,tys,tms,db,names,req))) (\st'.
      ht_bind (if HD line = 88 then
                 ht_bind (ht_full_axiom (ht_unblock tms) (TL line))
                         (\p. SOME(if ht_flt_policy p then [] else [p]))
               else SOME []) (\xs.
      ht_bind (ht_block_fold lines st') (\gs.
        SOME(FST gs,APPEND xs (SND gs)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_block_fold;ht_spec_fold;ht_spec_step;ht_file_record;ht_ask] THEN
  SUBGOAL_THEN `!l s. ht_before_record l (ht_flat_state s) = ht_flat_state (ht_before_record l s)`
    (fun th -> REWRITE_TAC[th;HT_BLOCK_RECORD]) THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_before_record;ht_flat_state;FST;SND]);;

let HT_BLOCK_READER = prove
 (`!gs. ht_read_spec gs =
    ht_bind (ht_read_lines gs)
      (\ls. ht_block_fold ls ([],(0,[]),(0,[]),(0,[]),[],HIdle))`,
  REWRITE_TAC[ht_read_spec;ht_block_fold;ht_full_initial;ht_flat_state;HT_UNBLOCK_EMPTY]);;

let ht_block_rules =
  flat (map (CONJUNCTS o SPEC_ALL)
    [HT_BLOCK_READER;HT_BLOCK_STEP;HT_BLOCK_END;ht_block_record;
     HT_UNBLOCK_LENGTH;HT_UNBLOCK_EL;ht_block_at;ht_blocks;ht_branch_at;ht_push_slot]);;
