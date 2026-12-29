(* The X handler consumes the adjacent claim. Reflect both logical
   transitions, including the claim's original slot argument. *)
needs "../../proof/typed_drive.ml";;
needs "../../proof/typed_pins.ml";;

let ht_td_step = new_definition
 `ht_td_step policy line st =
    ht_bind (ht_full_record policy line st)
       (\mid. if HD line = 88 then ht_full_record policy (CONS 116 (TL line)) mid
              else SOME mid)`;;

let HT_TD_STEP = prove
 (`!policy line st st'. ht_full_live policy st /\ ht_td_step policy line st = SOME st'
    ==> ht_full_live policy st'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_step;HT_BIND] THEN
  ASM_CASES_TAC `HD (line:num list) = 88` THEN ASM_REWRITE_TAC[option_INJ] THEN MESON_TAC[HT_FULL_RECORD]);;

let ht_td_drain = new_definition
 `ht_td_drain policy bs st =
    ht_bind (ht_lines (MAP val (bs:byte list))) (\ls. ht_full_fold policy ls st)`;;

let HT_TD_EMPTY = prove
 (`!policy st. ht_td_drain policy [] st = ht_full_finish st`,
  REWRITE_TAC[ht_td_drain;MAP;ht_lines;ht_bind;ht_full_fold]);;

let HT_TD_LINE = prove
 (`!policy bs c xs more st st' g.
    ht_take_record bs = SOME(c,xs,more) /\
    ht_full_record policy (CONS (val c) (MAP val xs)) st = SOME st' /\
    ht_td_drain policy more st' = SOME g ==>
    ht_td_drain policy bs st = SOME g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_drain;HT_BIND] THEN STRIP_TAC THEN
  EXISTS_TAC `CONS (CONS (val (c:byte)) (MAP val (xs:byte list))) (x:(num list)list)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_OUTER_LINE THEN EXISTS_TAC `more:byte list` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_full_fold;ht_bind]]);;

let HT_TD_ADVANCE = prove
 (`!policy bs c xs more tail st st' g.
    ht_take_record bs = SOME(c,xs,more) /\ ht_ax_tail (val c) xs more tail /\
    ht_td_step policy (CONS (val c) (MAP val xs)) st = SOME st' /\
    ht_td_drain policy tail st' = SOME g ==>
    ht_td_drain policy bs st = SOME g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_step;HT_BIND;ht_ax_tail;HD;TL] THEN
  ASM_CASES_TAC `val (c:byte) = 88` THEN ASM_REWRITE_TAC[option_INJ] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`policy:term->bool`;`more:byte list`;`word 116:byte`;`xs:byte list`;
        `tail:byte list`] HT_TD_LINE) THEN CONV_TAC WORD_REDUCE_CONV THEN
    ASM_MESON_TAC[HT_TD_LINE];
    ASM_MESON_TAC[HT_TD_LINE]]);;

let HT_TD_STREAM = prove
 (`!policy body. ht_full_check policy (MAP val (APPEND ht_magic body)) =
                 ht_td_drain policy body ht_full_initial`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:ht_entry list#term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  REWRITE_TAC[ht_td_drain;ht_full_check;HT_BIND;HT_HEADER_BODY;APPEND_LCANCEL] THEN
  MESON_TAC[]);;
