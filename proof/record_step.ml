needs "../../proof/drain.ml";;

let HT_ADVANCE_EMPTY = prove
 (`!st. ht_advance [] st = NONE`,
  let none = prove (`!p:A option. ht_bind p (\x. NONE:B option) = NONE`,
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind]) in
  REWRITE_TAC[FORALL_PAIR_THM;ht_advance;ht_read_tyline;ht_read_tmline;ht_read_claim;
              ht_read_name;ht_read_inference;ht_bind;ht_text;MAP;NOT_CONS_NIL;none;
              COND_ID]);;
