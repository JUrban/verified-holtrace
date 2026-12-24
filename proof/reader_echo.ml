(* Use the same view for the local term and type tables of the appendix. *)
needs "../../proof/reader_table.ml";;
needs "../../proof/echo_gate.ml";;

let ht_echo_blocks = new_definition
 `ht_echo_blocks ls src tys tms wait =
    ht_echo_rows ls src (ht_unblock tys) (ht_unblock tms) wait`;;

let HT_ECHO_BLOCKS = prove
 (`(ht_echo_blocks [] src tys tms wait = NONE) /\
  (ht_echo_blocks (CONS line lines) src tys tms wait =
    if line = [] then NONE
    else if wait then
      if line = [116;33] /\ ~(LENGTH(ht_unblock tms) = 0) then
        ht_bind (ht_echo_blocks lines src tys tms F) (\ps. SOME(CONS (EL 0 (ht_unblock tms)) ps))
      else NONE
    else if ht_kind line = 1 /\ ht_local_type line then
      ht_bind (ht_full_type src (ht_unblock tys) line)
        (\a. ht_echo_blocks lines src (ht_push_slot a tys) tms F)
    else if ht_kind line = 2 /\ ht_local_term line then
      ht_bind (ht_full_term (ht_unblock tys) (ht_unblock tms) line)
        (\q. ht_echo_blocks lines src tys (ht_push_slot q tms) F)
    else if ht_echo_ref line then ht_echo_blocks lines src tys tms T
    else if (HD line = 82 /\ lines = [[116;33]]) \/
            (HD line = 68 /\ ALL ht_law_tail lines) then SOME []
    else NONE)`,
  REWRITE_TAC[ht_echo_blocks;HT_UNBLOCK_PUSH;ht_echo_rows;LENGTH_EQ_NIL;EL]);;

let HT_ECHO_BLOCK_START = prove
 (`!ls src. ht_echo_rows ls src [] [] F = ht_echo_blocks ls src (0,[]) (0,[]) F`,
  REWRITE_TAC[ht_echo_blocks;HT_UNBLOCK_EMPTY]);;

let ht_index_rules =
  PURE_REWRITE_RULE[HT_ECHO_BLOCK_START] (SPEC_ALL ht_echo_gate) ::
  PURE_REWRITE_RULE[HT_ECHO_BLOCK_START] (SPEC_ALL ht_echo_test) ::
  CONJUNCTS (SPEC_ALL HT_ECHO_BLOCKS) @ ht_block_rules;;
