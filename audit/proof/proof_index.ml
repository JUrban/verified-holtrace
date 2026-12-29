(* A second reader for an already checked proof. Keep just the types,
   terms, declarations and claimed sequents. In particular there is no
   inference checking or search for a proof of the combined goal here. *)
needs "../proof/full_stream.ml";;

let ht_index_state = new_definition
 `ht_index_state (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
                 names:(num list)list,req:ht_request) = (ds,tys,tms,db)`;;

let ht_index_line = new_definition
 `ht_index_line line (ds,tys,tms,db) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds tys line) (\ty. SOME(ds,CONS ty tys,tms,db))
    else if ht_kind line = 2 then
      ht_bind (ht_full_term tys tms line) (\tm. SOME(ds,tys,CONS tm tms,db))
    else if ht_kind line = 3 then
      ht_bind (ht_read_claim tms line) (\hp. SOME(ds,tys,tms,CONS hp db))
    else if ht_kind line = 4 then SOME(ds,tys,tms,db)
    else if HD line = 67 then
      ht_bind (ht_full_define tms (TL line)) (\d. SOME(CONS d ds,tys,tms,db))
    else if HD line = 65 then
      ht_bind (ht_full_subset ds tys tms (LENGTH db) (TL line))
        (\q. SOME(CONS (FST q) ds,tys,tms,db))
    else SOME(ds,tys,tms,db)`;;

let ht_index_end = new_definition
 `ht_index_end (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list) =
     SOME(ds,db)`;;

let ht_index_fold = new_recursive_definition list_RECURSION
 `(ht_index_fold [] st = ht_index_end st) /\
  (ht_index_fold (CONS line lines) st =
      ht_bind (ht_index_line line st) (ht_index_fold lines))`;;

let ht_proof_index = new_definition
 `ht_proof_index bs =
    ht_bind (ht_read_lines bs) (\ls. ht_index_fold ls (ht_index_state ht_full_initial))`;;

let HT_INDEX_LINE = prove
 (`!policy line st st'. ht_full_record policy line st = SOME st' ==>
    ht_index_line line (ht_index_state st) = SOME(ht_index_state st')`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_record;ht_index_line;ht_index_state] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let HT_INDEX_FOLD = prove
 (`!policy ls st ds hp.
    ht_full_live policy st /\ ht_full_fold policy ls st = SOME(ds,hp)
    ==> ?db. ht_index_fold ls (ht_index_state st) = SOME(ds,db) /\
             ht_full_db policy ds db`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_fold;ht_full_finish;ht_full_live;
                ht_index_fold;ht_index_end;ht_index_state;HT_OPTION_GUARD;
                HT_BIND;option_INJ;PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[ht_full_fold;HT_BIND;ht_index_fold] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_INDEX_LINE th;ht_bind]) THEN
    ASM_MESON_TAC[HT_FULL_RECORD]]);;

let HT_PROOF_INDEX = prove
 (`!policy bs ds hp. ht_full_check policy bs = SOME(ds,hp) ==>
    ?db. ht_proof_index bs = SOME(ds,db) /\ ht_full_db policy ds db`,
  SUBGOAL_THEN `!policy. ht_full_live policy ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL];
    REWRITE_TAC[ht_full_check;ht_proof_index;HT_BIND] THEN
    ASM_MESON_TAC[HT_INDEX_FOLD]]);;
