(* The pending value selects an actual introduction in the current
   theory and the same declaration as the full record parser. *)
needs "../../proof/dread_code.ml";;
needs "../../proof/bijclaim.ml";;

let ht_dr_row = new_definition
 `ht_dr_row ds i d <=>
    i < LENGTH(FILTER ht_subset_entry ds) /\ EL i (FILTER ht_subset_entry ds) = d`;;

let ht_dr_request = new_definition
 `ht_dr_request rep d =
    HIntroduce d (if rep then HD(TL(ht_entry_facts d)) else HD(ht_entry_facts d))`;;

let ht_dr_pending = new_definition
 `ht_dr_pending ctx ds req s <=>
    ?i d rep. ht_dr_row ds i d /\ req = ht_dr_request rep d /\ (rep \/ i = 0) /\
      read (memory :> bytes64 (word_add ctx (word 392))) s =
        (if rep then word(3+i) else word 2)`;;

let HT_DR_MEMBER = prove
 (`!ds i d. ht_dr_row ds i d ==> MEM d ds /\ ht_subset_entry d`,
  REWRITE_TAC[ht_dr_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM d (FILTER ht_subset_entry ds)` MP_TAC THENL
   [ASM_MESON_TAC[MEM_EL];
    REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]]);;

let HT_DR_INTRO = prove
 (`!ctx ds d s. ht_subset_entry d /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 2 ==>
    ht_dr_pending ctx (CONS d ds) (HIntroduce d (HD(ht_entry_facts d))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_dr_pending] THEN
  MAP_EVERY EXISTS_TAC [`0`;`d:ht_entry`;`F`] THEN
  ASM_REWRITE_TAC[ht_dr_row;FILTER;LENGTH;EL;HD;ht_dr_request;LT_0]);;

let HT_DR_FACT = prove
 (`!rep n k a b vs pred.
     ht_dr_request rep (HSubset n k a b vs pred) =
     HIntroduce (HSubset n k a b vs pred) (ht_bj_fact rep k a b vs pred)`,
  REWRITE_TAC[ht_dr_request;ht_entry_facts;ht_bj_fact;HD;TL]);;

let HT_DR_STEP = prove
 (`!policy ds tys tms db labels req args i.
    ht_full_replaceable req /\ i < LENGTH(FILTER ht_subset_entry ds) /\
    ht_read_index (LENGTH(FILTER ht_subset_entry ds)) args = SOME(i,[]) ==>
    ht_full_record policy (CONS 68 args) (ds,tys,tms,db,labels,req) =
      SOME(ds,tys,tms,db,labels,ht_dr_request T (EL i (FILTER ht_subset_entry ds)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_full_record;ht_kind;HD;TL;NOT_CONS_NIL;ht_full_companion;ht_dr_request;
    LET_DEF;LET_END_DEF;ht_bind;FST;SND;ARITH]);;

let ht_dread_spec =
 `!pc stack ra ctx tbl a bs policy ds tys tms db labels req.
    ht_full_replaceable req /\ LENGTH bs < 2 EXP 64 - 1 /\
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,339);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) [(word pc,339);(stack,8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dread_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?next. ht_full_record policy (CONS 68 (MAP val bs)) (ds,tys,tms,db,labels,req) =
                      SOME(ds,tys,tms,db,labels,next) /\ ht_dr_pending ctx ds next s))
     (ht_dr_changes ctx stack)`;;

let HT_DREAD_MACHINE = prove
 (ht_dread_spec,
  REWRITE_TAC[HT_OI_COUNT;ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`LENGTH(FILTER ht_subset_entry ds)`,`n:num`] (SPEC_ALL HT_DR_CODE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `ht_dr_request T (EL i (FILTER ht_subset_entry ds))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_DR_STEP THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_dr_pending] THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`EL i (FILTER ht_subset_entry ds)`;`T`] THEN
  ASM_REWRITE_TAC[ht_dr_row]);;
