(* The driver proof works for either sequent policy. The mode here is
   a logical parameter of the handler contract, not a runtime switch. *)
needs "../../proof/set_stream.ml";;

(* The handler only needs well-typed term slots. In particular its
   archive can contain claims justified in an extended signature.
   HT_POLICY_SOUND still proves the whole pure replay from scratch. *)
let ht_term_live = new_definition
 `ht_term_live (tys:type list,tms,db:(term list#term)list,names:(num list)list,pending:ht_rule option)
    <=> ALL ht_wt tms`;;

let HT_TERM_LIVE = prove
 (`!line st st'. ht_term_live st /\ ht_set_advance line st = SOME st' ==> ht_term_live st'`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_term_live] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ;ALL] THEN
  MESON_TAC[HT_TM_WT;ALL]);;

let HT_TERM_INITIAL = prove
 (`ht_term_live ht_initial`, REWRITE_TAC[ht_initial;ht_term_live;ALL]);;

let ht_policy_live = new_definition
 `ht_policy_live use_sets st <=>
     if use_sets then ht_term_live st else ht_live st`;;

let ht_policy_advance = new_definition
 `ht_policy_advance use_sets line st =
    if use_sets then ht_set_advance line st else ht_advance line st`;;

let ht_policy_drain = new_definition
 `ht_policy_drain use_sets bs st =
     if use_sets then ht_set_drain bs st else ht_drain (LENGTH bs) bs st`;;

let ht_policy_stream = new_definition
 `ht_policy_stream use_sets bs =
    ht_bind (ht_strip ht_magic bs)
      (\body. ht_policy_drain use_sets body ht_initial)`;;

let ht_policy_check = new_definition
 `ht_policy_check use_sets bs = if use_sets then ht_set_check bs else ht_check bs`;;

let ht_policy_derives = new_definition
 `ht_policy_derives use_sets h p <=> if use_sets then ht_derives h p else (h |- p)`;;

let HT_POLICY_LIVE = prove
 (`!use_sets line st st'. ht_policy_live use_sets st /\
     ht_policy_advance use_sets line st = SOME st' ==> ht_policy_live use_sets st'`,
  REWRITE_TAC[FORALL_BOOL_THM;ht_policy_live;ht_policy_advance;
              HT_TERM_LIVE;HT_ADVANCE_LIVE]);;

let HT_POLICY_START = prove
 (`!use_sets. ht_policy_live use_sets ht_initial`,
  REWRITE_TAC[ht_policy_live;HT_TERM_INITIAL;HT_LIVE_INITIAL;COND_ID]);;

let HT_POLICY_NONCLAIM = prove
 (`!c use_sets xs st. ~(c = 116) ==>
      ht_policy_advance use_sets (CONS c xs) st = ht_advance (CONS c xs) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_policy_advance] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC HT_SET_OTHER THEN
  ASM_REWRITE_TAC[ht_kind;HD] THEN REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let HT_POLICY_EMPTY = prove
 (`!use_sets st. ht_policy_drain use_sets [] st = ht_finish_state st`,
  REWRITE_TAC[ht_policy_drain;HT_SET_DRAIN_EMPTY;ht_drain;LENGTH;COND_ID]);;

let HT_POLICY_STEP = prove
 (`!use_sets bs c xs rest st goal. ht_take_record bs = SOME(c,xs,rest) ==>
    (ht_policy_drain use_sets bs st = SOME goal <=>
      ?st'. ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
            ht_policy_drain use_sets rest st' = SOME goal)`,
  REWRITE_TAC[FORALL_BOOL_THM;ht_policy_drain;ht_policy_advance;
              HT_RECORD_STEP;HT_SET_RECORD_STEP]);;

let HT_POLICY_STREAM = prove
 (`!use_sets bs. ht_policy_stream use_sets bs = ht_policy_check use_sets (MAP val bs)`,
  REWRITE_TAC[FORALL_BOOL_THM;ht_policy_stream;ht_policy_check;ht_policy_drain;
              GSYM HT_STREAM_CHECK;GSYM HT_SET_STREAM_CHECK;
              ht_stream_check;ht_set_stream_check]);;

let HT_POLICY_SOUND = prove
 (`!use_sets bs h p. ht_policy_stream use_sets bs = SOME(h,p)
                     ==> ht_policy_derives use_sets h p`,
  REWRITE_TAC[FORALL_BOOL_THM;HT_POLICY_STREAM;ht_policy_derives;ht_policy_check;
              HT_CHECK_SOUND;HT_SET_SOUND]);;
