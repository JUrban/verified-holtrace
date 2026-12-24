(* Prove the application branch against the same publication contract
   as the other term handlers. No spill of the context arguments. *)
let HT_FUSED_CALL bs xs base offset ra step =
  X86_SUBROUTINE_SIM_TAC
   (ht_wrape_mc,HT_WRAPE_EXEC,522,ht_operand_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ht_operand_changes;
      HT_FAST_RETURN] HT_OPERAND_SUBROUTINE)
   [bs;`pc + 522`;mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stack:int64`),
       mk_comb(`word:num->int64`,mk_small_numeral offset));
    mk_comb(`word:num->int64`,mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral ra));
    base;xs;`word_add a (word(LENGTH(bs:byte list))):int64`;`tbl:int64`] step;;


let HT_FUSED_STEPS steps =
  EVERY (map (fun i -> X86_STEPS_TAC HT_WRAPE_EXEC [i] THEN HT_FAST_STACK_TAC) steps);;

let HT_FUSED_FAIL =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY (ht_wrap_frame_tac 216);;

let HT_FUSED_ARGUMENTS = prove
 (`!names types nodes ks ts tys tms us vs xs t p q.
    ht_graph (ht_tykey names) types ks /\ ht_dag names types nodes ts /\
    LENGTH ks < 2 EXP 31 /\ LENGTH ts < 2 EXP 31 /\
    ht_entries (ht_type_slot types) us tys /\
    ht_entries (ht_reference types nodes) vs tms /\
    ht_read_args (LENGTH tys) (LENGTH tms) xs = SOME(t,p,q) ==>
    ?i j l x y.
      nodes i (EL p vs) /\ nodes j (EL q vs) /\
      types (SUC l) (typeof (EL p vs)) /\ types x (typeof (EL q vs)) /\ types y (EL t us) /\
      EL t tys = word y /\ EL p tms = ht_ref i (SUC l) /\ EL q tms = ht_ref j x /\
      welltyped (EL p vs) /\ welltyped (EL q vs) /\
      i < 2 EXP 31 /\ j < 2 EXP 31 /\ SUC l < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`types:num->type->bool`;`nodes:num->term->bool`;
      `tys:int64 list`;`tms:int64 list`;`us:type list`;`vs:term list`;
      `xs:num list`;`t:num`;`p:num`;`q:num`] HT_COMB_REFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> if fst(strip_comb(concl th)) = `ht_dag`
    then STRIP_ASSUME_TAC(REWRITE_RULE[HT_DAG_GRAPH] th) else failwith "graph") THEN
  SUBGOAL_THEN `0 < f /\ i < 2 EXP 31 /\ j < 2 EXP 31 /\
                f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  MP_TAC(SPEC `f:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`j:num`;`l:num`;`x:num`;`y:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DAG_WT]);;

let HT_FUSED_OFFSET = prove
 (`!i l. SUC l < 2 EXP 31 ==>
    word_zx (word_sx (word_add (ht_ref i (SUC l))
       (word(1 * val (ht_ref i (SUC l)) + 18446744073709551614))):int32):int64 =
    word (2*l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MULT_CLAUSES;WORD_ADD;WORD_VAL] THEN
  TRANS_TAC EQ_TRANS `word_zx (word(2*l):int32):int64` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2*l=l+l`;ARITH_RULE `SUC l=l+1`;WORD_ADD;ht_ref] THEN
    AP_TERM_TAC THEN SIMP_TAC[WORD_SX_ZX;WORD_ZX_ADD;DIMINDEX_32;DIMINDEX_64;ARITH] THEN
    REWRITE_TAC[prove (`!x y:int32. word_zx (word_join x y:int64):int32 = y`,BITBLAST_TAC)] THEN
    CONV_TAC WORD_REDUCE_CONV THEN MATCH_ACCEPT_TAC (prove
      (`!w:int32. word_add (word_add w (word 1))
        (word_add (word_add w (word 1)) (word 4294967294)) = word_add w w`,BITBLAST_TAC));
    REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `SUC n < 2 EXP 31 ==> 2*n < 2 EXP 32`]]);;

let HT_FUSED_TAG = prove
 (`!n. n < 2 EXP 63 ==>
    word_or (word n) (word 9223372036854775808):int64 =
    word_add (word n) (word 9223372036854775808)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
  REWRITE_TAC[ARITH_RULE `9223372036854775808 = 2 EXP 63`;WORD_EQ_BITS;BIT_WORD_AND;
              BIT_WORD_POW2;BIT_WORD_0;DIMINDEX_64] THEN
  SUBGOAL_THEN `~bit 63 (word n:int64)` MP_TAC THENL
   [MP_TAC(ISPEC `word n:int64` MSB_VAL) THEN
    REWRITE_TAC[DIMINDEX_64;ARITH_RULE `64-1=63`;VAL_WORD] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 63 ==> n < 2 EXP 64`] THEN ASM_ARITH_TAC;
    MESON_TAC[]]);;

let HT_FUSED_PACK = prove
 (`!x y. x < 2 EXP 31 /\ y < 2 EXP 31 ==>
    word_add (word_or (word_shl (word x) 31) (word 9223372036854775808)) (word y) =
      ht_pack 2 x y /\
    word_or (word_add (word y) (word_shl (word x) 31)) (word 9223372036854775808) =
      ht_pack 2 x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD] THEN
  ASM_SIMP_TAC[HT_FUSED_TAG;ARITH_RULE `x < 2 EXP 31 ==> 2 EXP 31 * x < 2 EXP 63`;
    ARITH_RULE `x < 2 EXP 31 ==> y < 2 EXP 31 ==> y + 2 EXP 31 * x < 2 EXP 63`] THEN
  REWRITE_TAC[GSYM WORD_ADD;ht_pack] THEN AP_TERM_TAC THEN ARITH_TAC);;

let HT_WRAPE = prove
 (ht_wrap_term_goal ht_wrape_mc 101,
  ht_wrap_term_start HT_WRAPE_EXEC THEN
  SUBGOAL_THEN `val(word(LENGTH(tms:int64 list)):int64) = LENGTH tms /\
                val(word slots:int64) = slots /\ LENGTH tms <= 2 EXP 61 /\
                LENGTH (tms:int64 list) < 2 EXP 64 /\ LENGTH(tys:int64 list) < 2 EXP 64 /\
                LENGTH (bs:byte list) < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
    TRY (MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(tms:int64 list) < slots` THENL
   [ALL_TAC; X86_STEPS_TAC HT_WRAPE_EXEC (1--5) THEN HT_FUSED_FAIL] THEN
  X86_STEPS_TAC HT_WRAPE_EXEC (1--8) THEN
  HT_FUSED_CALL `bs:byte list` `tys:int64 list` `tb:int64` 8 50 9 THENL
   [ASM_REWRITE_TAC[WORD_SUB_REFL;WORD_ADD_0;ARITH];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `t:num` `ys:byte list` THENL
   [HT_FUSED_STEPS [10;11;12] THEN HT_FUSED_FAIL;ALL_TAC] THEN
  HT_FUSED_STEPS (10--14) THEN
  SUBGOAL_THEN `LENGTH(ys:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  HT_FUSED_CALL `ys:byte list` `tms:int64 list` `mb:int64` 16 73 15 THENL
   [ASM_REWRITE_TAC[ARITH;
      WORD_RULE `word_add a (word_sub x y):int64 = word_sub (word_add a x) y`];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `p:num` `zs:byte list` THENL
   [HT_FUSED_STEPS (16--19) THEN HT_FUSED_FAIL;ALL_TAC] THEN
  HT_FUSED_STEPS (16--19) THEN
  SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  HT_FUSED_CALL `zs:byte list` `tms:int64 list` `mb:int64` 24 92 20 THENL
   [ASM_REWRITE_TAC[ARITH;
      WORD_RULE `word_add a (word_sub x y):int64 = word_sub (word_add a x) y`];ALL_TAC] THEN
  HT_FAST_STACK_TAC THEN HT_FAST_SPLIT_TAC `q:num` `cs:byte list` THENL
   [HT_FUSED_STEPS (21--25) THEN HT_FUSED_FAIL;ALL_TAC] THEN
  HT_FUSED_STEPS [21;22] THEN
  HT_VAL_TAC [`LENGTH(cs:byte list)`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_EQ_NIL]) THEN
  HT_OPERAND_SPLIT `cs:byte list = []` THENL
   [ALL_TAC;HT_FUSED_STEPS (23--27) THEN HT_FUSED_FAIL] THEN
  HT_FUSED_STEPS (23--28) THEN
  SUBGOAL_THEN `ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = SOME(t,p,q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_read_args;ht_read_pair;ht_bind;FST;SND;MAP];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (ts:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `ks:int64 list`;`ts:int64 list`;`tys:int64 list`;`tms:int64 list`;
      `us:type list`;`vs:term list`;`MAP val (bs:byte list)`;`t:num`;`p:num`;`q:num`]
      HT_FUSED_ARGUMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `EL p tms = ht_ref i (SUC l)`;
     ASSUME `EL q tms = ht_ref j x`;ASSUME `EL t tys = (word y:int64)`]) THEN
  X86_STEPS_TAC HT_WRAPE_EXEC (29--33) THEN
  SUBGOAL_THEN `8 * val(word(2*l):int64) = 16*l` ASSUME_TAC THENL
   [MP_TAC(SPEC `l:num` HT_PAIR_OFFSET) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `read R8 s33 = word (2*l) /\ read RSI s33 = ht_pack 2 x y`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[HT_FUSED_PACK;HT_REF_HALVES;HT_FUSED_OFFSET];ALL_TAC] THEN
  X86_VSTEPS_TAC HT_WRAPE_EXEC [34] THEN
  SUBGOAL_THEN
   `read ZF s34 <=> Comb (EL p vs) (EL q vs) has_type (EL t us)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_FUSED_PACK;HT_REF_HALVES;HT_FUSED_OFFSET;
                 VAL_WORD_SUB_EQ_0;VAL_EQ;HT_COMB_TYPE] THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
         `SUC l`;`x:num`;`y:num`;`typeof(EL p vs)`;`typeof(EL q vs)`;`EL t us:type`;
         `tybase:int64`;`s33:x86state`] HT_FUN_READ) THEN
    ASM_REWRITE_TAC[SUC_SUB1;ht_key_reads] THEN MESON_TAC[];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s34" THEN
  ASM_CASES_TAC `Comb (EL p vs) (EL q vs) has_type (EL t us)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC; X86_STEPS_TAC HT_WRAPE_EXEC (35--37) THEN HT_FUSED_FAIL] THEN
  X86_STEPS_TAC HT_WRAPE_EXEC (35--45) THEN HT_FAST_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [MATCH_MP HT_REF_HALVES (CONJ (ASSUME `i < 2 EXP 31`) (ASSUME `SUC l < 2 EXP 31`));
    MATCH_MP HT_REF_HALVES (CONJ (ASSUME `j < 2 EXP 31`) (ASSUME `x < 2 EXP 31`));
    MATCH_MP HT_FUSED_PACK (CONJ (ASSUME `i < 2 EXP 31`) (ASSUME `j < 2 EXP 31`))]) THEN
  SUBGOAL_THEN `~(val(ht_pack 2 i j) < 2 EXP 63)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_UPPER_PACK THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC(SPECL [`cap:num`;`ht_pack 2 i j`] HT_TERM_HASH_BOUND) THEN
  SUBGOAL_THEN `cap <= 2 EXP 60` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_wrape_mc,HT_WRAPE_EXEC,273,ht_near_mc,
     REWRITE_RULE[HT_STORAGE;ht_heads] HT_TERM_PAIR)
   [`ts:int64 list`;`ht_pack 2 i j`;`base:int64`;`cap:num`;`heads:int64`;
    `pc + 273`;`word_sub stack (word 8):int64`;`word (pc + 185):int64`] 46 THEN
  HT_FAST_STACK_TAC THEN
  ASM_CASES_TAC `val(read RAX s46) = 0` THENL
   [SUBGOAL_THEN `read RAX s46 = word 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0];ALL_TAC] THEN
    X86_STEPS_TAC HT_WRAPE_EXEC (47--50) THEN HT_FUSED_FAIL;ALL_TAC] THEN
  MP_TAC(SPECL [`ht_term_hash cap`;`cap:num`;`ts:int64 list`;`ht_pack 2 i j`;
     `base:int64`;`heads:int64`;`2 EXP 28`;`s46:x86state`] HT_INTERN_MAX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `ts:int64 list`;`i:num`;`j:num`;`EL p vs:term`;`EL q vs:term`;`EL t us:type`;
      `cap:num`;`base:int64`;`heads:int64`;`s46:x86state`] HT_APPLY_POST) THEN
  ASM_REWRITE_TAC[ht_apply_post;ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  ABBREV_TAC `id = val (read RAX s46)` THEN
  SUBGOAL_THEN `read RAX s46 = word id /\ val (word id:int64) = id` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "id" THEN REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  SUBGOAL_THEN `id < 2 EXP 31 /\ LENGTH (ts':int64 list) = MAX (LENGTH(ts:int64 list)) id /\
                val(word(LENGTH(ts:int64 list)):int64) = LENGTH ts` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH (ts':int64 list) <= cap` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `8 * LENGTH (tms:int64 list) + 8 <= 8 * slots` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_WRAPE_EXEC (47--60) THEN ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [ALL_TAC;ht_wrap_frame_tac 216] THEN
  SUBGOAL_THEN `LENGTH (us:type list) = LENGTH (tys:int64 list) /\
                LENGTH (vs:term list) = LENGTH (tms:int64 list)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM (fun th -> MATCH_ACCEPT_TAC (CONJUNCT1(REWRITE_RULE[ht_entries] th)));ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  EXISTS_TAC `Comb (EL p vs) (EL q vs)` THEN
  ASM_REWRITE_TAC[HT_COMB_PARSE;ht_bind;FST;SND;LET_DEF;LET_END_DEF;ht_term_commit] THEN
  MAP_EVERY EXISTS_TAC [`nodes':num->term->bool`;`ts':int64 list`;`CONS (ht_ref id y) tms`] THEN
  ASM_SIMP_TAC[ht_term_fields;LENGTH;ht_dictionary;HT_STORAGE;ht_heads;
               HT_ENTRIES_CONS;HT_ARENA_CONS;ht_arena;HT_EMIT_REF;GSYM WORD_ADD;ADD1] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[ht_reference] THEN MAP_EVERY EXISTS_TAC [`id:num`;`y:num`] THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN
      `typeof (Comb (EL p vs) (EL q vs)) = EL t us`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `Comb (EL p vs) (EL q vs) has_type (EL t us)` THEN
    SIMP_TAC[GSYM HT_HAS_TYPE];
    MATCH_MP_TAC HT_REFERENCES_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`types:num->type->bool`;`nodes:num->term->bool`] THEN ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;
