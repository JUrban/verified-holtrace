(* The external result and 72-byte scratch allowance are exactly those of
   args.ml. Internally all three operands use one slot decoder. *)
needs "../../proof/args.ml";;
needs "../../proof/operand_read.ml";;
needs "../../proof/quartet.ml";;

let ht_fast_args_mc = define_assert_from_elf "ht_fast_args_mc" "../fast_args.o"
 ([0x41;0x51;0x49;0xb9;0x00;0x00;0x00;0x00;0x00;0x00;0x00;0x08;0xe8;0x3a;
  0x00;0x00;0x00;0x72;0x2e;0x50;0x48;0x8b;0x4c;0x24;0x08;0x4c;0x8b;0x44;
  0x24;0x18;0xe8;0x28;0x00;0x00;0x00;0x72;0x1b;0x50;0x48;0x8b;0x4c;0x24;
  0x10;0xe8;0x1b;0x00;0x00;0x00;0x72;0x0d;0x48;0x85;0xf6;0x75;0x08;0x48;
  0x89;0xc1;0x58;0x5a;0x41;0x59;0xc3;0x58;0x58;0x41;0x59;0x48;0xc7;0xc2;
  0xff;0xff;0xff;0xff;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_operand_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_quartet_mc))));;

let HT_FAST_ARGS_EXEC = X86_MK_EXEC_RULE ht_fast_args_mc;;

let HT_FAST_READ = prove
 (`!n bs z s i ys.
     ht_read_index n (MAP val bs) = SOME(i,ys) /\
     ht_input s (word_sub z (word(LENGTH bs))) bs ==>
     ?cs. ys = MAP val cs /\ LENGTH cs <= LENGTH bs /\
          ht_input s (word_sub z (word(LENGTH cs))) cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` STRIP_ASSUME_TAC) o MATCH_MP HT_READ_TRAIL) THEN
  EXISTS_TAC `zs:byte list` THEN
  UNDISCH_TAC `ht_input s (word_sub z (word(LENGTH(bs:byte list)))) bs` THEN
  ASM_REWRITE_TAC[HT_INPUT_APPEND;LENGTH_APPEND;LE_ADD;LE_ADD2;WORD_ADD;
    WORD_RULE `word_add (word_sub z (word_add x y)) x:int64 = word_sub z y`] THEN
  SIMP_TAC[ARITH_RULE `n <= k + n`]);;

let HT_FAST_RETURN = prove
 (`!z xs stk ra res. ht_op_return z xs stk ra res =
      (\s. read RIP s = ra /\ read RSP s = word_add stk (word 8) /\
           ht_op_found z xs res s)`,
  REWRITE_TAC[FUN_EQ_THM;ht_op_return]);;

let ht_fast_args_spec =
  subst [`ht_fast_args_mc`,`ht_args_mc`] (concl HT_ARGS_SUBROUTINE);;

let HT_FAST_CALL bs xs base offset ra step =
  X86_SUBROUTINE_SIM_TAC
   (ht_fast_args_mc,HT_FAST_ARGS_EXEC,75,ht_operand_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ht_operand_changes;
      HT_FAST_RETURN] HT_OPERAND_SUBROUTINE)
   [bs;`pc + 75`;mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stack:int64`),
       mk_comb(`word:num->int64`,mk_small_numeral offset));
    mk_comb(`word:num->int64`,mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral ra));
    base;xs;`word_add a (word(LENGTH(bs:byte list))):int64`;`tbl:int64`] step;;

let HT_FAST_CUT = prove
 (`!n bs z s.
    ht_input s (word_sub z (word(LENGTH bs))) bs ==>
    ht_read_index n (MAP val bs) = NONE \/
    ?i cs. ht_read_index n (MAP val bs) = SOME(i,MAP val cs) /\
           LENGTH cs <= LENGTH bs /\ ht_input s (word_sub z (word(LENGTH cs))) cs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ht_read_index n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h ->
   MP_TAC (MATCH_MP HT_FAST_READ (CONJ th h)))) THEN
  MESON_TAC[option_INJ;PAIR_EQ]);;

let HT_FAST_SPLIT_TAC index tail =
  FIRST_ASSUM (fun th ->
    let f,args = strip_comb(concl th) in
    if f <> `ht_op_found` then failwith "result" else
    let z,xs,r,s = match args with [z;xs;r;s] -> z,xs,r,s | _ -> failwith "args" in
    let n,bs = rand(rator r),rand(rand r) in
    let cut = REWRITE_RULE[ht_input;WORD_RULE `word_sub(word_add a b) b:int64 = a`]
       (SPECL [n;bs;z;s] HT_FAST_CUT) in
    let use_result h =
      STRIP_ASSUME_TAC(REWRITE_RULE[h;ht_op_found;FST;SND;LENGTH_MAP] th) THEN ASSUME_TAC h in
    UNDISCH_THEN (concl th) (fun _ -> ALL_TAC) THEN
    MP_TAC cut THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 use_result
      (X_CHOOSE_THEN index (X_CHOOSE_THEN tail (CONJUNCTS_THEN2 use_result STRIP_ASSUME_TAC)))));;

let HT_FAST_STACK_TAC =
  HT_ARGS_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [ARITH_RULE `24+8=32`;WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
    WORD_RULE `word_add (word_sub s (word 24)) (word 8):int64 = word_sub s (word 16)`;
    WORD_RULE `word_add (word_sub s (word 32)) (word 8):int64 = word_sub s (word 24)`;
    WORD_RULE `word_add (word_sub s (word 16)) (word 24):int64 = word_add s (word 8)`;
    WORD_RULE `word_add (word_sub s (word 24)) (word 16):int64 = word_sub s (word 8)`;
    WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`]);;

let HT_FAST_STEPS_TAC steps =
  EVERY (map (fun i -> X86_STEPS_TAC HT_FAST_ARGS_EXEC [i] THEN HT_FAST_STACK_TAC) steps);;

let HT_FAST_EXIT_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_read_args;ht_read_pair;ht_bind;ht_args_result;FST;SND];;

let HT_FAST_LOAD_TAC i result =
  X86_VSTEPS_TAC HT_FAST_ARGS_EXEC [i] THEN HT_FAST_STACK_TAC THEN
  SUBGOAL_THEN result ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s"^string_of_int i);;

let HT_FAST_ARGS = prove
 (ht_fast_args_spec,
  REWRITE_TAC[ALL;fst HT_FAST_ARGS_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(bs:byte list) < 2 EXP 64 /\ LENGTH(tys:int64 list) < 2 EXP 64 /\
                LENGTH(tms:int64 list) < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FAST_ARGS_EXEC [1;2;3] THEN HT_ARGS_STACK_TAC THEN
  HT_FAST_CALL `bs:byte list` `tys:int64 list` `base:int64` 16 17 4 THENL
   [ASM_REWRITE_TAC[WORD_SUB_REFL;WORD_ADD_0;ARITH];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `i:num` `ys:byte list` THENL
   [HT_FAST_STEPS_TAC (5--8) THEN HT_FAST_EXIT_TAC;ALL_TAC] THEN
  HT_FAST_STEPS_TAC [5;6] THEN
  HT_FAST_LOAD_TAC 7 `read RCX s7 = word(LENGTH(tms:int64 list))` THEN
  HT_FAST_LOAD_TAC 8 `read R8 s8 = arena` THEN HT_FAST_STEPS_TAC [9] THEN
  SUBGOAL_THEN `LENGTH(ys:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  HT_FAST_CALL `ys:byte list` `tms:int64 list` `arena:int64` 24 35 10 THENL
   [ASM_REWRITE_TAC[ARITH;
      WORD_RULE `word_add a (word_sub x y):int64 = word_sub (word_add a x) y`];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `j:num` `zs:byte list` THENL
   [HT_FAST_STEPS_TAC (11--15) THEN HT_FAST_EXIT_TAC;ALL_TAC] THEN
  HT_FAST_STEPS_TAC [11;12] THEN
  HT_FAST_LOAD_TAC 13 `read RCX s13 = word(LENGTH(tms:int64 list))` THEN
  HT_FAST_STEPS_TAC [14] THEN
  SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  HT_FAST_CALL `zs:byte list` `tms:int64 list` `arena:int64` 32 48 15 THENL
   [ASM_REWRITE_TAC[ARITH;
      WORD_RULE `word_add a (word_sub x y):int64 = word_sub (word_add a x) y`];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `k:num` `us:byte list` THENL
   [HT_FAST_STEPS_TAC (16--21) THEN HT_FAST_EXIT_TAC;ALL_TAC] THEN
  HT_FAST_STEPS_TAC [16;17] THEN
  HT_VAL_TAC [`LENGTH(us:byte list)`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_EQ_NIL]) THEN
  HT_OPERAND_SPLIT `us:byte list = []` THEN
  HT_FAST_STEPS_TAC (18--23) THEN HT_FAST_EXIT_TAC THENL
   [ASM_REWRITE_TAC[MAP;ht_args_result;FST;SND];
    SUBGOAL_THEN `~(MAP val (us:byte list) = [])` ASSUME_TAC THENL
     [ASM_MESON_TAC[LENGTH_MAP;LENGTH_EQ_NIL];ASM_REWRITE_TAC[ht_args_result]]]);;
