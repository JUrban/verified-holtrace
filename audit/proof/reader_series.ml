(* Export at file boundaries with a single traversal. Each branch
   writes into a list tail, so even a large tree needs no repeated
   copying of its descendants. *)
needs "../../proof/reader_table.ml";;

let HT_SEQ_SPLIT = prove
 (`!f g:num->A. !w n.
     list_of_seq (\i. if i < w then f i else g (i-w)) n =
     APPEND (list_of_seq f (if n < w then n else w)) (list_of_seq g (n-w))`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_APPEND;LENGTH_LIST_OF_SEQ;EL_APPEND] THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC) THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `i < n /\ ~(i < w) ==> i - w < n - w`]);;

let HT_SEQ_HEAD = prove
 (`!f:num->A. !n. list_of_seq f n =
    if n = 0 then [] else CONS (f 0) (list_of_seq (\i. f (i+1)) (n-1))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL [ASM_REWRITE_TAC[list_of_seq];ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH;LENGTH_LIST_OF_SEQ;EL_CONS] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `i < n /\ ~(i = 0) ==> i-1 < n-1`;
               ARITH_RULE `~(i = 0) ==> i-1+1 = i`]);;

let ht_branch_list = new_definition
 `ht_branch_list b n tail = APPEND (list_of_seq (ht_branch_at b) n) (tail:A list)`;;

let ht_forest_list = new_definition
 `ht_forest_list bs n = list_of_seq (ht_blocks bs) n:A list`;;

let HT_BRANCH_SINGLE = prove
 (`!x:A n tail. ht_branch_list (HSingle x) n tail =
     if n = 0 then tail else CONS x (ht_branch_list (HSingle x) (n-1) tail)`,
  REWRITE_TAC[ht_branch_list] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [HT_SEQ_HEAD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[APPEND;ht_branch_at] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM;ht_branch_at]);;

let HT_BRANCH_JOIN = prove
 (`!x:A w l r n tail. ht_branch_list (HJoin x w l r) n tail =
     if n = 0 then tail else
     CONS x (ht_branch_list l (if n-1 < w then n-1 else w)
                           (ht_branch_list r (n-1-w) tail))`,
  REWRITE_TAC[ht_branch_list] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [HT_SEQ_HEAD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[APPEND;ht_branch_at;ADD_EQ_0;ARITH;ADD_SUB;
    ARITH_RULE `i + 1 <= w <=> i < w`;HT_SEQ_SPLIT;APPEND_ASSOC;ETA_AX]);;

let HT_FOREST_EMPTY = prove
 (`!n. (ht_forest_list [] n:A list) =
     if n = 0 then [] else CONS (HD []) (ht_forest_list [] (n-1))`,
  REWRITE_TAC[ht_forest_list] THEN GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [HT_SEQ_HEAD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ht_blocks] THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM;ht_blocks]);;

let HT_FOREST_MORE = prove
 (`!b bs n. (ht_forest_list (CONS b bs) n:A list) =
     ht_branch_list (SND b) (if n < FST b then n else FST b) (ht_forest_list bs (n-FST b))`,
  REWRITE_TAC[ht_forest_list;ht_branch_list] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[ht_blocks;HT_SEQ_SPLIT] THEN REWRITE_TAC[ETA_AX]);;

let HT_BLOCK_ENUM = prove
 (`!n bs. (ht_unblock (n,bs):A list) = ht_forest_list bs n`,
  REWRITE_TAC[ht_forest_list;ht_unblock;FST] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM;ht_block_at]);;

let ht_block_cut = new_definition
 `ht_block_cut ids grant line (ds,tys,tms,db,names,req) =
    if ~(line = []) /\ HD line = 65 then
      if ht_full_replaceable req then
        ht_bind (ht_full_subset ds (ht_unblock tys) (ht_unblock tms)
                                (LENGTH (ht_unblock db)) (TL line)) (\q.
          let d = ht_cut_key ids (FST q) in
          if ht_subset_test ds (ht_unblock db) (SND q) d
          then ht_full_install ds tys tms db names d else NONE)
      else NONE
    else ht_block_record grant line (ds,tys,tms,db,names,req)`;;

let HT_BLOCK_CUT = prove
 (`!ids grant line st f.
      ht_bind (ht_cut_record ids grant line (ht_flat_state st)) f =
      ht_bind (ht_block_cut ids grant line st) (\s. (f (ht_flat_state s):A option))`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_flat_state;ht_cut_record;ht_block_cut;LET_DEF;LET_END_DEF;
    ht_full_record;ht_block_record;HT_BIND_BRANCH;HT_BIND_ASSOC;ht_bind;ht_full_install;
    HT_UNBLOCK_PUSH]);;

let ht_block_pass = new_definition
 `ht_block_pass src base grant ls st = ht_file_pass src base grant ls (ht_flat_state st)`;;

let HT_BLOCK_PASS = prove
 (`!src base grant ds tys tms n bs names req.
    ht_block_pass src base grant [] (ds,tys,tms,(n,bs),names,req) =
    if ht_unpublish req = HIdle then SOME(ds,ht_exports (ht_forest_list bs n)) else NONE`,
  REWRITE_TAC[ht_block_pass;ht_flat_state;ht_file_pass;ht_file_end;HT_BLOCK_ENUM]);;

let HT_BLOCK_NEXT = prove
 (`!src base grant line lines st.
    ht_block_pass src base grant (CONS line lines) st =
      ht_bind (ht_block_cut (ht_file_key src base (FST st)) grant line
                            (ht_before_record line st)) (ht_block_pass src base grant lines)`,
  SUBGOAL_THEN `(!l s. ht_before_record l (ht_flat_state s) = ht_flat_state (ht_before_record l s)) /\
                (!s. FST (ht_flat_state s) = FST s)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_before_record;ht_flat_state;FST];
    ASM_REWRITE_TAC[ht_block_pass;ht_file_pass;HT_BLOCK_CUT] THEN
    REWRITE_TAC[GSYM ht_block_pass;ETA_AX]]);;

let HT_BLOCK_INITIAL = prove
 (`!src base grant ls.
    ht_file_pass src base grant ls ht_full_initial =
    ht_block_pass src base grant ls ([],(0,[]),(0,[]),(0,[]),[],HIdle)`,
  REWRITE_TAC[ht_block_pass;ht_flat_state;ht_full_initial;HT_UNBLOCK_EMPTY]);;

let ht_series_rules =
  PURE_REWRITE_RULE[HT_BLOCK_INITIAL] (SPEC_ALL ht_file_add) ::
  map SPEC_ALL [HT_BRANCH_SINGLE;HT_BRANCH_JOIN;HT_FOREST_EMPTY;HT_FOREST_MORE;
                ht_block_cut;HT_BLOCK_NEXT;HT_BLOCK_PASS] @ ht_block_rules;;
