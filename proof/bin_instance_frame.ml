(* The builder sees the matcher's stack and scratch in its caller
   frame. The five saved arguments above the nested return slot are
   deliberately excluded from that frame's writable ranges. *)
needs "../../proof/bin_instance_calls.ml";;

let ht_bi_extra = new_definition
 `ht_bi_extra stack base ctx tmp =
    CONS (word_sub stack (word 8):int64,8)
      (CONS (word_sub stack (word 56),8) (ht_gg_writes (word_sub stack (word 56)) base ctx tmp))`;;

let ht_bi_writes = new_definition
 `ht_bi_writes stack nodes nt ctx ctl work base tmp =
    APPEND (ht_bb_zones nodes nt ctx ctl work)
           [(base:int64,2147483648);(tmp:int64,2147483648);(word_sub stack (word 184):int64,184)]`;;

let ht_bi_space = new_definition
 `ht_bi_space pc stack nodes nt ctx ctl work base tmp <=>
    ht_bb_space (pc+108) (word_sub stack (word 56)) nodes nt ctx ctl work /\
    ht_bw_space (pc+790) (word_sub stack (word 56)) nodes nt base ctx tmp /\
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_instance_mc);(stack,8);
       (word_sub base (word 16),16);(word_sub work (word 8),8)]
      (ht_bi_writes stack nodes nt ctx ctl work base tmp) /\
    ALLPAIRS nonoverlapping (ht_bb_zones nodes nt ctx ctl work)
      [(base,2147483648);(tmp,2147483648);(word_sub stack (word 184),184)] /\
    nonoverlapping (word_sub stack (word 184),184) (base,2147483648) /\
    nonoverlapping (word_sub stack (word 184),184) (tmp,2147483648)`;;

let ht_bi_quiet = new_definition
 `ht_bi_quiet nodes nt ctl work ws <=>
    ALLPAIRS nonoverlapping [(nodes:int64,2147483648);(nt:int64,536870912);
      (ctl:int64,56);(work:int64,1073741824)] ws`;;

let ht_bi_rules_space =
 [ht_bi_space;ht_bi_quiet;ht_bi_writes;ht_bb_zones;ht_gg_writes;ht_bi_extra;
  ht_bb_writes;ALLPAIRS;ALL;ALL_APPEND;fst HT_BIN_INSTANCE_EXEC];;

let ht_bi_space_tac =
  REWRITE_TAC ht_bi_rules_space THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;;

let HT_BI_AREAS = prove
 (`!pc stack nodes nt ctx ctl work base tmp.
    ht_bi_space pc stack nodes nt ctx ctl work base tmp ==>
    ht_bb_space (pc+108) (word_sub stack (word 56)) nodes nt ctx ctl work /\
    ht_bw_space (pc+790) (word_sub stack (word 56)) nodes nt base ctx tmp /\
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 48),40) /\
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 56),8) /\
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 56),56) /\
    nonoverlapping (word_sub work (word 8),8) (word_sub stack (word 8),8) /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      (ht_gg_writes (word_sub stack (word 56)) base ctx tmp)`,ht_bi_space_tac);;

let HT_BI_QUIET = prove
 (`!pc stack nodes nt ctx ctl work base tmp.
    ht_bi_space pc stack nodes nt ctx ctl work base tmp ==>
    ht_bi_quiet nodes nt ctl work [(word_sub stack (word 48),40)] /\
    ht_bi_quiet nodes nt ctl work [(word_sub stack (word 56),8)] /\
    ht_bi_quiet nodes nt ctl work [(word_sub stack (word 8),8);(word_sub stack (word 56),8)] /\
    ht_bi_quiet nodes nt ctl work (ht_gg_writes (word_sub stack (word 56)) base ctx tmp) /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 48),40)] /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 56),8)] /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 8),8);(word_sub stack (word 56),8)]`,
  REWRITE_TAC ht_bi_rules_space THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_space` (STRIP_ASSUME_TAC o REWRITE_RULE
    [ht_bb_space;ht_bb_layout;ALLPAIRS;ALL]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_BI_BORROW = prove
 (`!stack nodes nt ctx ctl work base tmp e s t ws.
    ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp) e s /\
    ht_bin_preserve ws s t /\
    (!r. ALL (nonoverlapping r) (ht_bi_extra stack base ctx tmp) ==> ALL (nonoverlapping r) ws)
    ==> ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp) e t`,
  REWRITE_TAC[ht_bb_caller] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_MORE THEN EXISTS_TAC `ws:(int64#num)list` THEN
  ASM_SIMP_TAC[ht_bb_writes;ALL;ALL_APPEND]);;

let HT_BI_FULL = prove
 (`!stack nodes nt ctx ctl work base tmp s e t.
    ht_bin_preserve [(word_sub stack (word 48),40)] s e /\
    ht_bb_caller (word_sub stack (word 56)) nodes nt ctx ctl work (ht_bi_extra stack base ctx tmp) e t
    ==> ht_bin_preserve (ht_bi_writes stack nodes nt ctx ctl work base tmp) s t`,
  REWRITE_TAC[ht_bb_caller] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `e:x86state` THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_BIN_PRESERVE_MORE THENL
   [EXISTS_TAC `[(word_sub stack (word 48):int64,40)]`;
    EXISTS_TAC `ht_bb_writes (word_sub stack (word 56)) nodes nt ctx ctl work
                  (ht_bi_extra stack base ctx tmp)`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC(FORALL_PAIR_THM::ht_bi_rules_space) THEN
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;
