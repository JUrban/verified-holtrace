(* In the statements build this replaces the goals half of reader_table.
   The proof side still uses ht_block_record and ordinary theorem slots. *)
let ht_statement_flat = new_definition
 `ht_statement_flat (ds:ht_entry list,tys,tms,n:num) =
    (ds,(ht_unblock tys:type list),(ht_unblock tms:term list),n)`;;

let ht_statement_index = new_definition
 `ht_statement_index line (ds,tys,tms,n) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds (ht_unblock tys) line) (\ty.
        SOME(ds,ht_push_slot ty tys,tms,n))
    else if ht_kind line = 2 then
      ht_bind (ht_statement_term (ht_unblock tys) (ht_unblock tms) line) (\tm.
        SOME(ds,tys,ht_push_slot tm tms,n))
    else if ht_kind line = 3 then SOME(ds,tys,tms,n+1)
    else if HD line = 67 then
      ht_bind (ht_full_define (ht_unblock tms) (TL line)) (\d. SOME(CONS d ds,tys,tms,n))
    else if HD line = 65 then
      ht_bind (ht_full_subset ds (ht_unblock tys) (ht_unblock tms) n (TL line))
        (\q. SOME(CONS (FST q) ds,tys,tms,n))
    else if HD line = 68 then
      ht_bind (ht_full_companion ds (TL line)) (\d. SOME(ds,tys,tms,n))
    else if ht_kind line = 4 \/ HD line = 88 \/
            MEM (HD line) [66;69;70;80;82;83;84;85;86;90]
         then SOME(ds,tys,tms,n) else NONE`;;

let HT_STATEMENT_INDEX = prove
 (`!line st f. ht_bind (ht_statement_step line (ht_statement_flat st)) f =
              ht_bind (ht_statement_index line st) (\s. (f (ht_statement_flat s):A option))`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_statement_flat;ht_statement_step;ht_statement_index;
              HT_BIND_BRANCH;HT_BIND_ASSOC;ht_bind;HT_UNBLOCK_PUSH]);;

let ht_statement_run = new_definition
 `ht_statement_run ls st = ht_statement_fold ls (ht_statement_flat st)`;;

let HT_STATEMENT_END = prove
 (`!ds tys tms n. ht_statement_run [] (ds,tys,tms,n) =
    if ht_signature ds then SOME(ds,[]) else NONE`,
  REWRITE_TAC[ht_statement_run;ht_statement_fold;ht_statement_flat;ht_statement_end]);;

let HT_STATEMENT_RUN = prove
 (`!line lines ds tys tms n.
    ht_statement_run (CONS line lines) (ds,tys,tms,n) =
      ht_bind (ht_statement_index line (ds,tys,tms,n)) (\st'.
      ht_bind (if HD line = 88 then
                 ht_bind (ht_full_axiom (ht_unblock tms) (TL line))
                         (\p. SOME(if ht_flt_policy p then [] else [p]))
               else SOME []) (\xs.
      ht_bind (ht_statement_run lines st') (\gs.
        SOME(FST gs,APPEND xs (SND gs)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_statement_run;ht_statement_fold;HT_STATEMENT_INDEX] THEN
  REWRITE_TAC[ht_ask;ht_statement_flat;FST;SND]);;

let HT_STATEMENT_READER = prove
 (`!gs. ht_read_statements gs =
    ht_bind (ht_read_lines gs)
      (\ls. ht_statement_run ls ([],(0,[]),(0,[]),0))`,
  REWRITE_TAC[ht_read_statements;ht_statement_run;ht_statement_start;
              ht_statement_flat;HT_UNBLOCK_EMPTY]);;

let ht_block_rules =
  flat (map (CONJUNCTS o SPEC_ALL)
    [HT_STATEMENT_READER;HT_STATEMENT_RUN;HT_STATEMENT_END;ht_statement_index;
     ht_statement_term;ht_application_type;ht_block_record;HT_UNBLOCK_LENGTH;HT_UNBLOCK_EL;ht_block_at;ht_blocks;
     ht_branch_at;ht_push_slot]);;
