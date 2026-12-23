(* The general route additionally assigns operator numbers at file
   boundaries and collects the empty-hypothesis claims for later files.
   Enumerate the theorem archive only once at the end of each file. *)
needs "../../proof/reader_table.ml";;

let ht_block_range = new_definition
 `ht_block_range a i n = list_of_seq (\k. ht_block_at a (i+k):A) n`;;

let HT_BLOCK_RANGE = prove
 (`!a i n. ht_block_range a i n =
    if n = 0 then [] else CONS (ht_block_at a i:A) (ht_block_range a (i+1) (n-1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_block_range] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[list_of_seq];ALL_TAC] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH;LENGTH_LIST_OF_SEQ;EL_CONS] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `~(n = 0) ==> 0 < n`;ADD_CLAUSES];
    ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `m < SUC(n - 1) /\ ~(n = 0) ==> m < n`;
                 ARITH_RULE `m < SUC(n - 1) /\ ~(m = 0) ==> m-1 < n-1`] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let HT_BLOCK_ENUM = prove
 (`!a. (ht_unblock a:A list) = ht_block_range a 0 (FST a)`,
  REWRITE_TAC[ht_unblock;ht_block_range;ADD_CLAUSES;ETA_AX]);;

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
 (`!src base grant ds tys tms db names req.
    ht_block_pass src base grant [] (ds,tys,tms,db,names,req) =
    if ht_unpublish req = HIdle then SOME(ds,ht_exports (ht_block_range db 0 (FST db))) else NONE`,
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
    ht_block_pass src base grant ls ([],(0,0,[],[]),(0,0,[],[]),(0,0,[],[]),[],HIdle)`,
  REWRITE_TAC[ht_block_pass;ht_flat_state;ht_full_initial;HT_UNBLOCK_EMPTY]);;

let ht_series_rules =
  PURE_REWRITE_RULE[HT_BLOCK_INITIAL] (SPEC_ALL ht_file_add) ::
  map SPEC_ALL [HT_BLOCK_RANGE;ht_block_cut;HT_BLOCK_NEXT;HT_BLOCK_PASS] @ ht_block_rules;;
