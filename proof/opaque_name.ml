(* The C suffix is compared from right to left, before dereferencing
   the equation slot. The byte count comes from the slot decoder. *)
needs "../../proof/opaque_match.ml";;

let ht_on_frame = new_definition
 `ht_on_frame = MAYCHANGE [RIP;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_on_saved = new_definition
 `ht_on_saved s t <=>
    read RAX t = read RAX s /\ read R15 t = read R15 s /\ read RSP t = read RSP s /\
    ht_claim_regs s t /\ read memory t = read memory s`;;

let HT_ON_KEEP = prove
 (`!s t. ht_on_frame s t ==> ht_on_saved s t`,
  REWRITE_TAC[ht_on_frame;ht_on_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_ON_STOP = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+478) /\ read RDX s = word 0)
     (\s. read RIP s = word(pc+502))
     ht_on_frame`,
  REWRITE_TAC[ht_on_frame;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_on_step_spec =
 `!pc a b x y n. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+478) /\ read R14 s = a /\ read RSI s = b /\ read RDX s = word(SUC n) /\
          read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x /\
          read (memory :> bytes8 (word_add b (word (1 * val (word n:int64))))) s = y)
     (\s. if x = y then read RIP s = word(pc+478) /\ read R14 s = a /\ read RSI s = b /\ read RDX s = word n
          else read RIP s = word(pc+737))
     ht_on_frame`;;

let HT_ON_BYTE = prove
 (`!x:byte. word (val (word_zx x:int64) MOD 256):byte = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let HT_ON_STEP = prove
 (ht_on_step_spec,
  REWRITE_TAC[ht_on_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(word(SUC n):int64 = word 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC;VAL_WORD_0];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_OG_EXEC [2;3] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `SUC n = n+1`;WORD_SUB_ADD]) THEN
  X86_STEPS_TAC HT_OG_EXEC [4;5] THEN RULE_ASSUM_TAC (REWRITE_RULE[HT_ON_BYTE]) THEN
  ht_og_branch `(x:byte) = y` 6 THENL
   [ALL_TAC;X86_STEPS_TAC HT_OG_EXEC [7]] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ON_READ = prove
 (`!n xs s a x. LENGTH xs = n /\ SUC n < 2 EXP 64 /\ ht_input s a (APPEND xs [x]) ==>
    ht_input s a xs /\ read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x`,
  REWRITE_TAC[HT_INPUT_APPEND;HT_INPUT_CONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `LENGTH (xs:byte list) = n`]) THEN
  ASM_SIMP_TAC[MULT_CLAUSES;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `SUC n < k ==> n < k`]);;

let ht_on_loop_spec =
 `!n xs ys pc a b.
    LENGTH xs = n /\ LENGTH ys = n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+478) /\ read R14 s = a /\ read RSI s = b /\ read RDX s = word n /\
          ht_input s a xs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+737) \/ read RIP s = word(pc+502) /\ xs = ys)
     ht_on_saved`;;

let HT_ON_LOOP = prove
 (ht_on_loop_spec,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPEC `pc:num` HT_ON_STOP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_ON_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] THEN
  let split xs ts x =
    MP_TAC(ISPEC xs LIST_SNOC_EXISTS) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL;NOT_SUC];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN ts (X_CHOOSE_THEN x
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))) in
  split `xs:byte list` `us:byte list` `x:byte` THEN
  split `ys:byte list` `vs:byte list` `y:byte` THEN
  SUBGOAL_THEN `LENGTH(us:byte list) = n /\ LENGTH(vs:byte list) = n` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let look us a x =
    MP_TAC(SPECL [`n:num`;us;`s:x86state`;a;x] HT_ON_READ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] in
  look `us:byte list` `a:int64` `x:byte` THEN look `vs:byte list` `b:int64` `y:byte` THEN
  MP_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`x:byte`;`y:byte`;`n:num`] HT_ON_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ASSUME_TAC o MATCH_MP HT_ON_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`us:byte list`;`vs:byte list`;`pc:num`;`a:int64`;`b:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_on_saved] (ASSUME `ht_on_saved s t`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(us:byte list) = n`;ASSUME `LENGTH(vs:byte list) = n`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_on_saved s t` THEN
  UNDISCH_TAC `ht_on_saved t u` THEN REWRITE_TAC[ht_on_saved;ht_claim_regs] THEN MESON_TAC[]);;

let ht_on_open_frame = new_definition
 `ht_on_open_frame = MAYCHANGE [RIP;R14;R15;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_ON_OPEN_KEEP = prove
 (`!s t. ht_on_open_frame s t ==>
    ht_og_saved s t /\ read RAX t = read RAX s /\ read RDX t = read RDX s`,
  REWRITE_TAC[ht_on_open_frame;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_on_open_spec =
 `!pc ctx pin a b n m.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+445) /\ read RBX s = ctx /\ read R14 s = a /\ read RDX s = n /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
          read (memory :> bytes64 pin) s = b /\
          read (memory :> bytes64 (word_add pin (word 8))) s = m)
     (\s. if n = word 18446744073709551615 \/ ~(n = m) then read RIP s = word(pc+737)
          else read RIP s = word(pc+478) /\ read R15 s = pin /\ read RSI s = b /\
               read R14 s = word_sub a n)
     ht_on_open_frame`;;

let HT_ON_OPEN = prove
 (ht_on_open_spec,
  REWRITE_TAC[ht_on_open_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1] THEN ht_og_branch `n:int64 = word 18446744073709551615` 2 THENL
   [ALL_TAC;X86_STEPS_TAC HT_OG_EXEC [3;4] THEN ht_og_branch `n:int64 = m` 5 THENL
     [X86_STEPS_TAC HT_OG_EXEC [6;7];ALL_TAC]] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ON_TAIL = prove
 (`!bs xs ys a s.
    bs = APPEND xs ys /\ ht_input s a bs ==>
    ht_input s (word_sub (word_add a (word(LENGTH bs))) (word(LENGTH ys))) ys`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[HT_INPUT_APPEND;LENGTH_APPEND;WORD_ADD;WORD_ADD_ASSOC;
    WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN SIMP_TAC[]);;

let HT_ON_FINISH = prove
 (`!s t u. ht_og_saved s t /\ ht_on_saved t u ==> ht_og_saved s u`,
  REWRITE_TAC[ht_og_saved;ht_on_saved;ht_claim_regs] THEN MESON_TAC[]);;

let ht_on_suffix_spec =
 `!pc ctx pin a b n bs ys. LENGTH bs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+445) /\ read RBX s = ctx /\ read R14 s = word_add a (word(LENGTH bs)) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
          read (memory :> bytes64 pin) s = b /\
          read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH ys) /\
          ht_input s a bs /\ ht_input s b ys)
     (\s. read RIP s = word(pc+737) \/
          read RIP s = word(pc+502) /\ read R15 s = pin /\
          ?i. read RAX s = word i /\ ht_decode_slot n (MAP val bs) = SOME(i,MAP val ys))
     ht_og_saved`;;

let HT_ON_SUFFIX = prove
 (ht_on_suffix_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`pin:int64`;`word_add a (word(LENGTH(bs:byte list))):int64`;
    `b:int64`;`read RDX s`;`word(LENGTH(ys:byte list)):int64`] HT_ON_OPEN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_ON_OPEN_KEEP)) THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ISPEC `ht_decode_slot n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `zs:num list` ASSUME_TAC))) THENL
   [UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s` THEN
    ASM_REWRITE_TAC[ht_id_result] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `prefix:byte list` (X_CHOOSE_THEN `tail:byte list`
     STRIP_ASSUME_TAC) o MATCH_MP HT_SLOT_TRAIL) THEN
  UNDISCH_TAC `ht_id_result (ht_decode_slot n (MAP val (bs:byte list))) s` THEN
  REWRITE_TAC[ASSUME `ht_decode_slot n (MAP val (bs:byte list)) = SOME(i,zs)`] THEN
  ASM_REWRITE_TAC[ht_id_result;FST;SND;LENGTH_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tail:byte list) < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH(bs:byte list) < 2 EXP 64` THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(tail:byte list) = LENGTH(ys:byte list)` ASSUME_TAC THENL
   [SUBGOAL_THEN `word(LENGTH(tail:byte list)):int64 = word(LENGTH(ys:byte list))` MP_TAC THENL
     [ASM_MESON_TAC[];ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT]];ALL_TAC] THEN
  let addr = `word_sub (word_add a (word(LENGTH(bs:byte list)))) (word(LENGTH(tail:byte list))):int64` in
  MP_TAC(SPECL [`bs:byte list`;`prefix:byte list`;`tail:byte list`;`a:int64`;`s:x86state`] HT_ON_TAIL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_TAC] THEN
  UNDISCH_THEN `bs:byte list = APPEND prefix tail` (K ALL_TAC) THEN
  MP_TAC(SPECL [`LENGTH(ys:byte list)`;`tail:byte list`;`ys:byte list`;`pc:num`;addr;`b:int64`]
    HT_ON_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_saved](ASSUME `ht_og_saved s t`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(tail:byte list) = LENGTH(ys:byte list)`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE;
      ASSUME `LENGTH(tail:byte list) = LENGTH(ys:byte list)`];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_on_saved] h) THEN
    ASSUME_TAC(MATCH_MP HT_ON_FINISH (CONJ (ASSUME `ht_og_saved s t`) h)))) THEN
  STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `i:num` THEN REWRITE_TAC[]);;
