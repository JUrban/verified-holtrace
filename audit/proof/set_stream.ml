(* The only semantic difference between the two transitions is at t.
   All other opcodes reuse the original transition literally. *)
needs "../../proof/claim_set.ml";;
needs "../../proof/record_step.ml";;

let ht_set_advance = new_definition
 `ht_set_advance line (tys,tms,db,names,pending) =
    if ht_kind line = 3 then
      ht_bind pending
        (\r. ht_bind (ht_read_claim tms line)
          (\hp. if ht_set_step r db hp then SOME(tys,tms,CONS hp db,names,NONE)
                else NONE))
    else ht_advance line (tys,tms,db,names,pending)`;;

let HT_SET_OTHER = prove
 (`!line st. ~(ht_kind line = 3) ==> ht_set_advance line st = ht_advance line st`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_set_advance] THEN SIMP_TAC[]);;

let HT_SET_ADVANCE = prove
 (`!line tys tms db names pending.
    ht_set_advance line (tys,tms,db,names,pending) =
    if ht_kind line = 1 then
      ht_bind (ht_read_tyline tys line)
        (\ty. SOME(CONS ty tys,tms,db,names,pending))
    else if ht_kind line = 2 then
      ht_bind (ht_read_tmline tys tms line)
        (\tm. SOME(tys,CONS tm tms,db,names,pending))
    else if ht_kind line = 3 then
      ht_bind pending
        (\r. ht_bind (ht_read_claim tms line)
          (\hp. if ht_set_step r db hp then SOME(tys,tms,CONS hp db,names,NONE)
                else NONE))
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH db) names line)
        (\name. SOME(tys,tms,db,CONS name names,pending))
    else if pending = NONE then
      ht_bind (ht_read_inference tys tms (LENGTH db) line)
        (\r. SOME(tys,tms,db,names,SOME r))
    else NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_set_advance;ht_advance] THEN
  ASM_CASES_TAC `ht_kind line = 3` THEN ASM_REWRITE_TAC[ARITH_EQ]);;

let ht_set_live = new_definition
 `ht_set_live (tys:type list,tms,db,names:(num list)list,pending:ht_rule option) <=>
     ALL ht_wt tms /\ ht_set_valid db`;;

let HT_SET_ADVANCE_LIVE = prove
 (`!line st st'. ht_set_live st /\ ht_set_advance line st = SOME st' ==> ht_set_live st'`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_set_live] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ;ALL] THEN
  MESON_TAC[HT_SET_EXTEND;HT_TM_WT;ALL]);;

let ht_set_fold = new_recursive_definition list_RECURSION
 `(ht_set_fold [] st = ht_finish_state st) /\
  (ht_set_fold (CONS line lines) st =
      ht_bind (ht_set_advance line st) (ht_set_fold lines))`;;

let HT_SET_FOLD = prove
 (`!lines tys tms db names pending.
    ht_set_fold lines (tys,tms,db,names,pending) =
    ht_bind (ht_reader lines tys tms (LENGTH db) names pending)
            (\ins. ht_set_replay ins db)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ht_set_fold;ht_finish_state;HT_SET_ADVANCE;ht_reader] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[ht_bind;ht_set_replay];ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_REWRITE_TAC[HT_BIND_ASSOC;ht_bind;ht_set_replay;HT_BIND_TEST;HT_BIND_MOVE;LENGTH]);;

let HT_SET_FOLD_CHECK = prove
 (`!bs. ht_set_check bs = ht_bind (ht_read_lines bs) (\ls. ht_set_fold ls ht_initial)`,
  REWRITE_TAC[ht_set_check;ht_resolve;HT_BIND_ASSOC;ht_initial;HT_SET_FOLD;LENGTH]);;

let HT_SET_ADVANCE_EMPTY = prove
 (`!st. ht_set_advance [] st = NONE`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_set_advance;HT_ADVANCE_EMPTY;ht_read_claim;ht_bind] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[prove(`!p:A option. ht_bind p (\x. NONE:B option) = NONE`,
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind])]);;

(* Use the whole-list definition for the correspondence theorem.
   For execution, unfold only HT_SET_DRAIN_EMPTY and HT_SET_DRAIN_MORE.
   Each successful record strictly shortens the unread suffix. *)
let ht_set_drain = new_definition
 `ht_set_drain bs st = ht_bind (ht_lines (MAP val (bs:byte list))) (\ls. ht_set_fold ls st)`;;

let HT_SET_DRAIN_EMPTY = prove
 (`!st. ht_set_drain [] st = ht_finish_state st`,
  REWRITE_TAC[ht_set_drain;MAP;ht_lines;ht_bind;ht_set_fold]);;

let HT_SET_DRAIN_MORE = prove
 (`!b bs st. ht_set_drain (CONS b bs) st =
      ht_bind (ht_take_line (CONS b bs))
       (\p. ht_bind (ht_set_advance (MAP val (FST p)) st)
                    (ht_set_drain (SND p)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  GEN_TAC THEN REWRITE_TAC[ht_set_drain;HT_BIND] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `lines:(num list)list` MP_TAC) THEN
    STRUCT_CASES_TAC (ISPEC `lines:(num list)list` list_CASES) THEN
    REWRITE_TAC[HT_NO_LINES;NOT_CONS_NIL;HT_TAKE_LINES;ht_set_fold;HT_BIND] THEN
    STRIP_TAC THEN
    EXISTS_TAC `xs:byte list,rest:byte list` THEN
    ASM_REWRITE_TAC[option_INJ;UNWIND_THM1;UNWIND_THM2];
    DISCH_THEN(X_CHOOSE_THEN `pieces:byte list#byte list` MP_TAC) THEN
    SPEC_TAC (`pieces:byte list#byte list`,`pieces:byte list#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `CONS (MAP val (p1:byte list)) x'` THEN
    ASM_REWRITE_TAC[HT_TAKE_LINES;ht_set_fold;ht_bind] THEN
    MAP_EVERY EXISTS_TAC [`p1:byte list`;`p2:byte list`] THEN ASM_REWRITE_TAC[]]);;

let ht_set_stream_check = new_definition
 `ht_set_stream_check bs = ht_bind (ht_strip ht_magic bs)
    (\rest. ht_set_drain rest ht_initial)`;;

let HT_SET_STREAM_CHECK = prove
 (`!bs. ht_set_stream_check bs = ht_set_check (MAP val bs)`,
  GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  SIMP_TAC[ht_set_stream_check;HT_SET_FOLD_CHECK;ht_set_drain;HT_BIND;
           HT_STRIP;HT_HEADER_BODY] THEN MESON_TAC[]);;

let HT_SET_RECORD_STEP = prove
 (`!bs c xs rest st goal. ht_take_record bs = SOME(c,xs,rest) ==>
    (ht_set_drain bs st = SOME goal <=>
      ?st'. ht_set_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
            ht_set_drain rest st' = SOME goal)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[HT_TAKE_RECORD;CONJUNCT1 ht_take_line;option_DISTINCT] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[HT_SET_DRAIN_MORE;ht_bind;MAP;HT_BIND]);;

let HT_SET_LIVE_INITIAL = prove
 (`ht_set_live ht_initial`,
  REWRITE_TAC[ht_initial;ht_set_live;ht_set_valid;ALL]);;

let HT_SET_STREAM_SOUND = prove
 (`!bs h p. ht_set_stream_check bs = SOME(h,p) ==> ht_derives h p`,
  REWRITE_TAC[HT_SET_STREAM_CHECK;HT_SET_SOUND]);;
