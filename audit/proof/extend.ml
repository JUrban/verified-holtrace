(* The same x86 caller is linked twice, with a different declaration
   handler in each copy. Both use the checked slot-writing continuation. *)
needs "../../proof/finish.ml";;
needs "../../proof/abstraction.ml";;

let ht_extend_bytes payload =
  let bytes th = map (dest_small_numeral o rand) (dest_list(rhs(concl th))) in
  [0x4c;0x3b;0x4c;0x24;0x38;0x73;0x62;0x41;0x51] @
  flat(replicate [0x48;0x8b;0x44;0x24;0x38;0x50] 6) @
  [0xe8;0x3a;0x00;0x00;0x00] @ bytes ht_finish_mc @
  [0x31;0xc0;0xc3] @ bytes payload;;

let ht_extend_comb_mc = define_assert_from_elf "ht_extend_comb_mc" "../extendcomb.o"
  (ht_extend_bytes ht_combine_mc);;
let ht_extend_abs_mc = define_assert_from_elf "ht_extend_abs_mc" "../extendabs.o"
  (ht_extend_bytes ht_abs_mc);;
let HT_EXTEND_COMB_EXEC = X86_MK_EXEC_RULE ht_extend_comb_mc;;
let HT_EXTEND_ABS_EXEC = X86_MK_EXEC_RULE ht_extend_abs_mc;;

let ht_extend_spec =
  `!names types nodes ks us vs bs a tbl tys tb tms mb tybase base ts cap heads slots pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\
    ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 152),152))
      [(word pc,LENGTH mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (tybase,16*LENGTH ks)] /\
    nonoverlapping (mb,8*slots) (base,16*cap) /\
    nonoverlapping (mb,8*slots) (heads,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH mc);(word_sub stack (word 152),216)]
                              [(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           read (memory :> bytes64 (word_add stack (word 56))) s = word slots /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_key_reads ks tybase s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_emit_post names types nodes vs ts
            (ht_read_tmline us vs (CONS octet (MAP val bs))) mb slots cap base heads s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 152),152);
                  memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(mb,8*slots)])`;;

let ht_extend_goal mc op =
  vsubst [lhs(concl mc),`mc:byte list`;mk_small_numeral op,`octet:num`] ht_extend_spec;;

let ht_arg_offsets = map (fun i ->
  WORD_RULE(vsubst [mk_small_numeral(8*i),`a:num`;mk_small_numeral(56-8*i),`b:num`]
    `word_add (word_sub s (word a)) (word 56):int64 = word_add s (word b)`))
   (1--6);;

let ht_saved_offsets = map (fun i ->
  WORD_RULE(vsubst [mk_small_numeral(8*i),`a:num`;mk_small_numeral(64-8*i),`b:num`]
    `word_add (word_sub s (word 64)) (word a):int64 = word_sub s (word b)`))
   (1--6);;

let HT_EXTEND_STACK_TAC =
  HT_COMB_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE (ht_arg_offsets @ ht_saved_offsets @
    [ARITH_RULE `48+8=56`; ARITH_RULE `56+8=64`]));;

let ht_extend_push_tac exec (i,x) =
  X86_VSTEPS_TAC exec [i] THEN
  SUBGOAL_THEN (vsubst [mk_var("s"^string_of_int i,`:x86state`),`s:x86state`;
                         x,`x:int64`] `read RAX s = x`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC ht_arg_offsets; ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s"^string_of_int i) THEN X86_STEPS_TAC exec [i+1] THEN
  HT_EXTEND_STACK_TAC;;

let ht_extend_start_tac exec =
  REWRITE_TAC[ALL;ALLPAIRS;fst exec;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_key_reads;ht_heads] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(tms:int64 list)):int64) = LENGTH tms /\
                val(word slots:int64) = slots /\ LENGTH tms <= 2 EXP 61`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
    TRY (MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ASM_CASES_TAC `LENGTH(tms:int64 list) < slots` THENL
   [ALL_TAC; X86_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN ASM_MESON_TAC[ht_entries;NOT_LT;LE_ANTISYM]] THEN
  X86_STEPS_TAC exec [1;2;3] THEN
  MAP_EVERY (ht_extend_push_tac exec)
    [4,`heads:int64`;6,`word cap:int64`;8,`word(LENGTH(ts:int64 list)):int64`;
     10,`base:int64`;12,`tybase:int64`;14,`mb:int64`] THEN
  X86_STEPS_TAC exec [16] THEN HT_EXTEND_STACK_TAC;;

let ht_extend_call_tac mc exec submc subth =
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,108,submc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_key_reads;
                 ht_heads;ht_comb_changes] subth)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ks:int64 list`;`us:type list`;`vs:term list`;`bs:byte list`;`a:int64`;`tbl:int64`;
    `tys:int64 list`;`tb:int64`;`tms:int64 list`;`mb:int64`;`tybase:int64`;`base:int64`;
    `ts:int64 list`;`cap:num`;`heads:int64`;`pc + 108`;`word_sub stack (word 64):int64`;
    `word(pc+50):int64`] 17;;

let ht_extend_finish_tac mc exec op =
  HT_EXTEND_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,50,ht_finish_mc,REWRITE_RULE[ht_arena] HT_FINISH)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;
    vsubst [mk_small_numeral op,`octet:num`]
      `ht_read_tmline us vs (CONS octet (MAP val (bs:byte list)))`;
    `mb:int64`;`tms:int64 list`;`slots:num`;`cap:num`;`base:int64`;`heads:int64`;
    `pc + 50`;`stack:int64`;`ra:int64`] 18;;

let ht_stack_slots = map (fun i ->
  WORD_RULE(vsubst [mk_small_numeral(8*i),`a:num`;mk_small_numeral(152-8*i),`b:num`]
    `word_sub s (word a):int64 = word_add (word_sub s (word 152)) (word b)`))
   (1--18);;

let ht_extend_tac mc exec submc subth op =
  ht_extend_start_tac exec THEN
  ht_extend_call_tac mc exec submc subth THENL
   [ASM_REWRITE_TAC ht_saved_offsets;ALL_TAC] THEN
  ht_extend_finish_tac mc exec op THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_stack_slots) THEN
  MONOTONE_MAYCHANGE_TAC;;

let HT_EXTEND_COMB = prove
 (ht_extend_goal ht_extend_comb_mc 101,
  ht_extend_tac ht_extend_comb_mc HT_EXTEND_COMB_EXEC
    ht_combine_mc HT_COMB_DECLARATION 101);;

let HT_EXTEND_ABS = prove
 (ht_extend_goal ht_extend_abs_mc 102,
  ht_extend_tac ht_extend_abs_mc HT_EXTEND_ABS_EXEC
    ht_abs_mc HT_ABS_DECLARATION 102);;
