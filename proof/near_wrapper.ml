(* The wrapper has already checked capacity. Forward the term references
   without duplicating them in a second stack frame. *)
let ht_near_outputs =
  [ht_decl_post;ht_dictionary;HT_STORAGE;ht_heads];;

let ht_near_wrap_tac mc exec submc subth op =
  ht_wrap_term_start exec THEN
  SUBGOAL_THEN `val(word(LENGTH(tms:int64 list)):int64) = LENGTH tms /\
                val(word slots:int64) = slots /\ LENGTH tms <= 2 EXP 61`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
    TRY (MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(tms:int64 list) < slots` THENL
   [ALL_TAC; X86_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 216] THEN
  X86_STEPS_TAC exec [1;2;3] THEN
  EVERY(map (fun i -> X86_STEPS_TAC exec [i] THEN
    (if i mod 2 = 1 then HT_WRAP_STACK_TAC else ALL_TAC)) (4--15)) THEN
  X86_STEPS_TAC exec (16--19) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,162,submc,REWRITE_RULE (ht_comb_changes::ht_near_outputs) (ht_wrap_term_rule subth))
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ks:int64 list`;`us:type list`;`vs:term list`;`bs:byte list`;`a:int64`;`tbl:int64`;
    `tys:int64 list`;`tb:int64`;`tms:int64 list`;`mb:int64`;`tybase:int64`;`base:int64`;
    `ts:int64 list`;`cap:num`;`heads:int64`;`pc + 162`;`word_sub stack (word 56):int64`;
    `word(pc+66):int64`] 20 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 7) (1--6));ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 7 1]) THEN
  X86_STEPS_TAC exec (21--25) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,127,ht_emit_mc,REWRITE_RULE (ht_arena::ht_near_outputs) HT_EMIT_DECL)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;
    vsubst [mk_small_numeral op,`octet:num`]
      `ht_read_tmline us vs (CONS octet (MAP val (bs:byte list)))`;
    `mb:int64`;`tms:int64 list`;`slots:num`;`cap:num`;`base:int64`;`heads:int64`;
    `pc + 127`;`word_sub stack (word 56):int64`;`word(pc+93):int64`] 26 THEN
  ht_wrap_branch exec 26 56 216 THEN
  ht_wrap_term_success exec 26 56;;

let HT_WRAPE = prove
 (ht_wrape_spec,ht_near_wrap_tac ht_wrape_mc HT_WRAPE_EXEC ht_combine_mc HT_COMB_DECLARATION 101);;

let HT_WRAPF = prove
 (ht_wrapf_spec,ht_near_wrap_tac ht_wrapf_mc HT_WRAPF_EXEC ht_abs_mc HT_ABS_DECLARATION 102);;
