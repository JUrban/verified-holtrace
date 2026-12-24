(* The streaming state keeps one pending rule. Claims discharge it against
   the current theorem database before extending that database. *)
needs "../proof/calculate.ml";;

let ht_advance = new_definition
 `ht_advance line (tys,tms,db,names,pending) =
    if ht_kind line = 1 then
      ht_bind (ht_read_tyline tys line)
        (\ty. SOME(CONS ty tys,tms,db,names,pending))
    else if ht_kind line = 2 then
      ht_bind (ht_read_tmline tys tms line)
        (\tm. SOME(tys,CONS tm tms,db,names,pending))
    else if ht_kind line = 3 then
      ht_bind pending
        (\r. ht_bind (ht_read_claim tms line)
          (\hp. if ht_eval r db = SOME hp then SOME(tys,tms,CONS hp db,names,NONE)
                else NONE))
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH db) names line)
        (\name. SOME(tys,tms,db,CONS name names,pending))
    else if pending = NONE then
      ht_bind (ht_read_inference tys tms (LENGTH db) line)
        (\r. SOME(tys,tms,db,names,SOME r))
    else NONE`;;

let ht_finish_state = new_definition
 `ht_finish_state (tys:type list,tms:term list,db,names:(num list)list,pending:ht_rule option) =
    if pending = NONE then ht_lookup db 0 else NONE`;;

let ht_fold_lines = new_recursive_definition list_RECURSION
 `(ht_fold_lines [] st = ht_finish_state st) /\
  (ht_fold_lines (CONS line lines) st =
      ht_bind (ht_advance line st) (ht_fold_lines lines))`;;

let HT_BIND_ASSOC = prove
 (`!v f g. ht_bind (ht_bind v (f:A->B option)) (g:B->C option) =
            ht_bind v (\x. ht_bind (f x) g)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind]);;

let HT_BIND_TEST = prove
 (`!p (q:A option) (f:A->B option).
    ht_bind (if p then q else NONE) f = (if p then ht_bind q f else NONE)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ht_bind]);;

let HT_BIND_MOVE = prove
 (`!p (q:A option) (f:A->B option).
    ht_bind q (\x. if p then f x else NONE) = (if p then ht_bind q f else NONE)`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let HT_FOLD_LINES = prove
 (`!lines tys tms db names pending.
    ht_fold_lines lines (tys,tms,db,names,pending) =
    ht_bind (ht_reader lines tys tms (LENGTH db) names pending)
            (\ins. ht_replay ins db)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ht_fold_lines;ht_finish_state;ht_advance;ht_reader] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[ht_bind;ht_replay];ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_REWRITE_TAC[HT_BIND_ASSOC;ht_bind;ht_replay;HT_BIND_TEST;HT_BIND_MOVE;LENGTH]);;

let ht_live = new_definition
 `ht_live (tys:type list,tms,db,names:(num list)list,pending:ht_rule option) <=>
     ALL ht_wt tms /\ ht_valid db`;;

let ht_initial = new_definition
 `ht_initial:(type list#term list#(term list#term)list#(num list)list#ht_rule option) =
   ([],[],[],[],NONE)`;;

let HT_LIVE_INITIAL = prove
 (`ht_live ht_initial`,
  REWRITE_TAC[ht_initial;ht_live;ht_valid;ALL]);;

let HT_TM_WT = prove
 (`!tys tms line tm. ht_read_tmline tys tms line = SOME tm ==> ht_wt tm`,
  REWRITE_TAC[HT_READ_TMLINE;ht_tmline;GSYM HT_HAS_TYPE] THEN MESON_TAC[]);;

let HT_DB_PUSH = prove
 (`!db r hp. ht_valid db /\ ht_eval r db = SOME hp ==> ht_valid(CONS hp db)`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_EVAL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MP_TAC(MATCH_MP HT_STEP th) THEN MP_TAC th) THEN
  REWRITE_TAC[ht_valid;ALL] THEN MESON_TAC[]);;

let HT_ADVANCE_LIVE = prove
 (`!line st st'. ht_live st /\ ht_advance line st = SOME st' ==> ht_live st'`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_advance;ht_live] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ;ALL] THEN
  MESON_TAC[HT_DB_PUSH;HT_TM_WT;ALL]);;

let HT_FINISH_LIVE = prove
 (`!st h p. ht_live st /\ ht_finish_state st = SOME(h,p) ==> h |- p`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_finish_state;ht_live;HT_OPTION_GUARD;HT_LOOKUP] THEN
  MESON_TAC[HT_GET]);;

let HT_FOLD_CHECK = prove
 (`!bs. ht_check bs = ht_bind (ht_read_lines bs) (\ls. ht_fold_lines ls ht_initial)`,
  REWRITE_TAC[ht_check;ht_resolve;HT_BIND_ASSOC;ht_initial;HT_FOLD_LINES;LENGTH]);;
