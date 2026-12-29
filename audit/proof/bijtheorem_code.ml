(* Reuse the native slot decoder. Every nonempty suffix, including
   another valid index, disqualifies a singleton claim. *)
needs "../../proof/bijpublish.ml";;

let ht_bijtheorem_mc = define_assert_from_elf "ht_bijtheorem_mc" "../bijtheorem.o"
 ([0x48;0x8b;0x8b;0x80;0x00;0x00;0x00;0x48;0x8b;0x93;0x90;0x00;
   0x00;0x00;0xe8;0x0c;0x00;0x00;0x00;0x48;0x85;0xd2;0x0f;0x84;
   0x35;0x01;0x00;0x00;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijpublish_mc))));;

let ht_bt_code =
  let bs = fst(chop_list 337 (dest_list(rhs(concl ht_bijtheorem_mc)))) in
  new_definition (mk_eq(`ht_bt_code:byte list`,mk_list(bs,`:byte`)));;

let HT_BT_EXEC = X86_MK_EXEC_RULE ht_bt_code;;
let HT_BT_CODE = REWRITE_RULE[ADD_CLAUSES] (BYTES_LOADED_SUBPROGRAM_RULE ht_bijtheorem_mc ht_bt_code 0);;
let HT_BT_TAIL = BYTES_LOADED_SUBPROGRAM_RULE ht_bijtheorem_mc ht_bijpublish_mc 337;;

let ht_bt_decode_spec =
 `!pc stack ra ctx tbl a bs n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
      [(word pc,337);(a,LENGTH bs);(tbl,512);(stack,8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bt_code /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+337) /\ read RSP s = stack /\
          ?i. read RAX s = word i /\ ht_decode_slot n (MAP val bs) = SOME(i,[]))
     (ht_op_frame stack)`;;

let HT_BT_DECODE = prove
 (ht_bt_decode_spec,
  REWRITE_TAC[ALL;ht_op_frame;C_ARGUMENTS;SOME_FLAGS;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BT_EXEC (1--3) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bt_code,HT_BT_EXEC,31,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc+31`;`word_sub stack (word 8):int64`;`word(pc+19):int64`] 4 THEN
  HT_PAIR_STACK_TAC THEN ASM_CASES_TAC `read RDX s4 = word 0` THENL
   [MP_TAC(INST [`s4:x86state`,`s:x86state`] (SPEC_ALL HT_OP_RESULT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
    X86_STEPS_TAC HT_BT_EXEC (5--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY MONOTONE_MAYCHANGE_TAC THEN DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    ABBREV_TAC `leftover:int64 = read RDX s4` THEN X86_STEPS_TAC HT_BT_EXEC [5] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;ASSUME `~(leftover:int64 = word 0)`]) THEN
    X86_STEPS_TAC HT_BT_EXEC (6--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY MONOTONE_MAYCHANGE_TAC]);;

let HT_BT_KEEP = prove
 (`!stack s t. ht_op_frame stack s t ==>
    ht_claim_regs s t /\ ht_protected (ht_bp_ws stack) s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_OP_KEEP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SUBWRITES_FRAME THEN
  EXISTS_TAC `[(word_sub stack (word 24):int64,24)]` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ht_subwrites;FORALL_PAIR_THM;ht_bp_ws;ALL] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_BT_RECORD = prove
 (`!ds us vs db names req i args tm policy.
    ALL (ht_in_language ds) vs /\
    ht_decode_slot (LENGTH vs) args = SOME(i,[]) /\ ht_slot vs i tm /\
    ht_full_claim policy ds db req [] tm ==>
    ht_full_record policy (CONS 116 args) (ds,us,vs,db,names,req) =
    SOME(ds,us,vs,CONS ([],tm) db,names,HIdle)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_SLOT] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP (ISPEC `vs:term list` HT_ABS_SLOT) (CONJ h k)))) THEN
  SUBGOAL_THEN `ht_read_claim vs (CONS 116 args) = SOME([],tm)` ASSUME_TAC THENL
   [REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN
    MAP_EVERY EXISTS_TAC [`[d:num]`;`args:num list`] THEN
    REWRITE_TAC[ht_indices;MAP;APPEND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_in_language ds tm` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  UNDISCH_THEN `tm = EL d (vs:term list)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[ht_full_record;NOT_CONS_NIL;ht_kind;HD;ARITH_EQ;ht_bind;FST;SND;ALL]);;

let HT_BT_EFFECT = prove
 (`!stack ctx cells ends room limit s t u.
    ht_claim_regs s t /\ ht_protected (ht_bp_ws stack) s t /\
    ht_bp_effect stack ctx cells ends room limit t u ==>
    ht_bp_effect stack ctx cells ends room limit s u`,
  REWRITE_TAC[ht_bp_effect;ht_bp_ws;ht_claim_regs;ht_protected;ALL] THEN MESON_TAC[]);;
