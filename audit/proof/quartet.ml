(* The first non-printable byte in a little-endian word. Carries or
   borrows beyond that byte need not classify later lanes correctly. *)
needs "../../proof/frame.ml";;

let ht_four_bytes = new_definition
 `ht_four_bytes (a:byte) (b:byte) (c:byte) (d:byte):int32 =
   word_join (word_join d c:int16) (word_join b a:int16)`;;

let ht_four_mask = new_definition
 `ht_four_mask (x:int32):int64 =
    word_zx (word_and
      (word_or (word_sub x (word 0x20202020)) (word_add x (word 0x01010101)))
      (word 0x80808080))`;;

let HT_FOUR_LANES = prove
 (`!a b c d.
    let m = ht_four_mask (ht_four_bytes a b c d) in
    if ht_print(val a) then
      if ht_print(val b) then
        if ht_print(val c) then
          if ht_print(val d) then m = word 0
          else m = word 0x80000000
        else word_and m (word 0xffffff) = word 0x800000
      else word_and m (word 0xffff) = word 0x8000
    else word_and m (word 0xff) = word 0x80`,
  REWRITE_TAC[ht_four_mask;ht_four_bytes;ht_print;LET_DEF;LET_END_DEF] THEN
  BITBLAST_TAC);;

let HT_FOUR_CTZ = prove
 (`!n (m:int64). n < 64 /\
      word_and m (word (2 EXP (n+1) - 1)) = word (2 EXP n)
      ==> ~(val m = 0) /\ ~(m = word 0) /\ word_ctz m = n`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o AP_TERM `val:int64->num`)) THEN
  SUBGOAL_THEN `2 EXP n < 2 EXP 64` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_EXP;ARITH];ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  SUBGOAL_THEN `~(val(m:int64) = 0)` ASSUME_TAC THENL
   [DISCH_THEN (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;MOD_0;ARITH_RULE `0 = x <=> x = 0`;EXP_EQ_0;ARITH])) THEN
    ASM_REWRITE_TAC[];ASM_SIMP_TAC[WORD_CTZ_UNIQUE_VAL]]);;

let HT_FOUR_FIRST = prove
 (`!a b c d.
    let m = ht_four_mask (ht_four_bytes a b c d) in
    if ht_print(val a) /\ ht_print(val b) /\ ht_print(val c) /\ ht_print(val d)
    then m = word 0
    else ~(val m = 0) /\ ~(m = word 0) /\
         word_ctz m = (if ~ht_print(val a) then 7
                       else if ~ht_print(val b) then 15
                       else if ~ht_print(val c) then 23 else 31)`,
  let ctz = map (fun n -> REWRITE_RULE[ARITH] (SPEC n HT_FOUR_CTZ))
    [`7`;`15`;`23`;`31`] in
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`a:byte`;`b:byte`;`c:byte`;`d:byte`] HT_FOUR_LANES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MAP_EVERY (fun q -> ASM_CASES_TAC q THEN ASM_REWRITE_TAC[] THEN
    TRY (DISCH_THEN ACCEPT_TAC) THEN TRY (FIRST (map MATCH_ACCEPT_TAC ctz)))
    [`ht_print(val(a:byte))`;`ht_print(val(b:byte))`;
     `ht_print(val(c:byte))`;`ht_print(val(d:byte))`] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC (last ctz) THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_quartet_mc = define_assert_from_elf "ht_quartet_mc" "../octets-4.o"
 ([0x48;0x89;0xf9;0x48;0x89;0xf2;0x48;0x83;0xfa;0x04;0x72;0x38;
  0x8b;0x01;0x8d;0xb0;0x01;0x01;0x01;0x01;0x2d;0x20;0x20;0x20;
  0x20;0x09;0xf0;0x25;0x80;0x80;0x80;0x80;0x75;0x0a;0x48;0x83;
  0xc1;0x04;0x48;0x83;0xea;0x04;0xeb;0xda;0x48;0x0f;0xbc;0xc0;
  0xc1;0xe8;0x03;0x80;0x3c;0x01;0x0a;0x75;0x33;0x48;0xff;0xc0;
  0x48;0x01;0xc1;0x48;0x29;0xc2;0xeb;0x15;0x48;0x83;0xea;0x01;
  0x72;0x22;0x8a;0x01;0x48;0xff;0xc1;0x2c;0x20;0x3c;0x5e;0x76;
  0xef;0x3c;0xea;0x75;0x13;0x48;0x89;0xce;0x48;0x29;0xfe;0x48;
  0x83;0xee;0x02;0x72;0x07;0x0f;0xb6;0x07;0x48;0xff;0xc7;0xc3;
  0x31;0xc0;0xc3] @ replicate 0x90 33);;

let HT_QUARTET_EXEC = X86_MK_EXEC_RULE ht_quartet_mc;;

let ht_quartet_loop = subst [`ht_quartet_mc`,`ht_frame_mc`] ht_frame_loop;;

let HT_QUARTET_TAIL = prove
 (let vs,body = strip_forall ht_quartet_loop in
  list_mk_forall(vs,subst [`pc + 68`,`pc + 6`] body),
  HT_FRAME_LOOP_TAC HT_QUARTET_EXEC `pc + 68`);;

let HT_INPUT_FOUR = prove
 (`!s x a b c d t.
    ht_input s x (CONS a (CONS b (CONS c (CONS d t)))) <=>
    read (memory :> bytes32 x) s = ht_four_bytes a b c d /\
    read (memory :> bytes8 x) s = a /\
    read (memory :> bytes8 (word_add x (word 1))) s = b /\
    read (memory :> bytes8 (word_add x (word 2))) s = c /\
    read (memory :> bytes8 (word_add x (word 3))) s = d /\
    ht_input s (word_add x (word 4)) t`,
  REWRITE_TAC[HT_INPUT_CONS;el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
    el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);ht_four_bytes;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_QUARTET_SHORT = prove
 (let bs,body = dest_forall ht_quartet_loop in
  mk_forall(bs,mk_imp(`LENGTH(bs:byte list) < 4`,body)),
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 68`
   `\s. read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
        read RDI s = a /\ read (memory :> bytes8 a) s = c /\
        read RCX s = word_add a (word count) /\ read RDX s = word(LENGTH bs) /\
        ht_input s (word_add a (word count)) bs` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_input] THEN X86_SIM_TAC HT_QUARTET_EXEC [1;2] THEN
    SUBGOAL_THEN `LENGTH(bs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]];
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_QUARTET_TAIL) THEN ASM_REWRITE_TAC[]]);;

let HT_FOUR_INDUCT = prove
 (`!P:byte list->bool.
   (!bs. LENGTH bs < 4 ==> P bs) /\
   (!p q r v t. P t ==> P (CONS p (CONS q (CONS r (CONS v t)))))
   ==> !bs. P bs`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "four")) THEN
  GEN_TAC THEN WF_INDUCT_TAC `LENGTH(bs:byte list)` THEN
  ASM_CASES_TAC `LENGTH(bs:byte list) < 4` THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun (x,h,t) ->
    MP_TAC(ISPEC x list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN h (X_CHOOSE_THEN t SUBST_ALL_TAC))) THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LENGTH;ARITH]) THEN CONTR_TAC (ASSUME `F`);ALL_TAC])
    [`bs:byte list`,`p:byte`,`a:byte list`;
     `a:byte list`,`q:byte`,`b:byte list`;
     `b:byte list`,`r:byte`,`d:byte list`;
     `d:byte list`,`v:byte`,`t:byte list`] THEN
  USE_THEN "four" MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let HT_FOUR_WORD = prove
 (`(!x:int32. (word_zx (word_zx x:int64)):int32 = x) /\
   (!x:int32. (word_sx (word_add (word_zx x:int64) (word 16843009)):int32) =
               word_add x (word 16843009))`,
  REPEAT CONJ_TAC THEN BITBLAST_TAC);;

let HT_FOUR_TEST = prove
 (`!x:int32. val (word_and
      (word_or (word_sub x (word 538976288)) (word_add x (word 16843009)))
      (word 2155905152)) = val(ht_four_mask x)`,
  REWRITE_TAC[ht_four_mask] THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC (ARITH_RULE `n < 2 EXP 32 ==> n < 2 EXP 64`) THEN
  REWRITE_TAC[GSYM DIMINDEX_32;VAL_BOUND]);;

let HT_QUARTET_STEP_TAC =
  REWRITE_TAC[HT_INPUT_FOUR;ht_input;LENGTH] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_QUARTET_EXEC [1] THEN
  SUBGOAL_THEN `~(val(word(SUC(SUC(SUC(SUC(LENGTH(t:byte list)))))):int64) < 4)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `SUC(SUC(SUC(SUC(LENGTH(t:byte list))))) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC];ALL_TAC] THEN
  X86_STEPS_TAC HT_QUARTET_EXEC (2--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_FOUR_WORD;HT_FOUR_TEST;GSYM ht_four_mask]) THEN
  MP_TAC(SPECL [`p:byte`;`q:byte`;`r:byte`;`v:byte`] HT_FOUR_FIRST) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC th THEN RULE_ASSUM_TAC(REWRITE_RULE[th;VAL_WORD_0]));;

let HT_QUARTET_FINISH_TAC k =
  let le = subst [k,`k:num`] `val(word(count+k):int64) < 2` in
  let cond = subst [k,`k:num`] `count+k < 2` in
  let diff = SPEC k (WORD_RULE `!k. word_sub (word_add (word_add a (word count)) (word k)) a:int64 =
                                     word(count+k)`) in
  SUBGOAL_THEN (mk_iff(le,cond)) (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[diff;th])) THENL
   [SUBGOAL_THEN (subst [k,`k:num`] `count+k < 2 EXP 64`) ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]];ALL_TAC] THEN
  ASM_CASES_TAC cond THENL
   [TRY (ASM_ARITH_TAC) THEN RULE_ASSUM_TAC (REWRITE_RULE[ASSUME cond]) THEN
    ASSUME_TAC (ASSUME cond) THEN X86_STEPS_TAC HT_QUARTET_EXEC [21;22] THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `count = 0` SUBST1_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]];
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME (mk_neg cond)]) THEN
    ASSUME_TAC (ASSUME (mk_neg cond)) THEN X86_STEPS_TAC HT_QUARTET_EXEC (21--23) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_SUB] THEN REPEAT(COND_CASES_TAC THEN TRY ASM_ARITH_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST [CONV_TAC WORD_RULE;BITBLAST_TAC]];;

let HT_QUARTET_HIT_TAC h k =
  let lf = subst [h,`h:byte`] `val(h:byte) = 10` in
  ASM_SIMP_TAC[HT_FRAME_STEP] THEN
  FIRST_X_ASSUM (fun th -> if lhs (concl th) = `read RAX s9` then
    MP_TAC th else failwith "offset") THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
  X86_STEPS_TAC HT_QUARTET_EXEC [10;11] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;EQT_ELIM (WORD_REDUCE_CONV `val(word 10:byte) = 10`)]) THEN
  ASM_CASES_TAC lf THEN ASM_REWRITE_TAC[ht_take_line;ht_framed;LENGTH;ADD_CLAUSES;FST;SND] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME lf]) THEN X86_STEPS_TAC HT_QUARTET_EXEC (12--20) THEN
    HT_QUARTET_FINISH_TAC k;
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME (mk_neg lf)]) THEN X86_STEPS_TAC HT_QUARTET_EXEC (12--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let HT_QUARTET_LOOP = prove
 (ht_quartet_loop,
  MATCH_MP_TAC HT_FOUR_INDUCT THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC HT_QUARTET_SHORT;ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY X_GEN_TAC [`p:byte`;`q:byte`;`r:byte`;`v:byte`;`t:byte list`] THEN
  DISCH_THEN (LABEL_TAC "next") THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ht_print(val(p:byte)) /\ ht_print(val(q:byte)) /\
                 ht_print(val(r:byte)) /\ ht_print(val(v:byte))` THENL
   [FIRST_ASSUM (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_SIMP_TAC[HT_FRAME_STEP;ARITH_RULE `(((n+1)+1)+1)+1=n+4`] THEN
    ENSURES_SEQUENCE_TAC `pc + 6`
     `\s. read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read (memory :> bytes8 a) s = c /\
          read RCX s = word_add a (word(count+4)) /\ read RDX s = word(LENGTH t) /\
          ht_input s (word_add a (word(count+4))) t` THEN
    CONJ_TAC THENL
     [HT_QUARTET_STEP_TAC THEN
      X86_STEPS_TAC HT_QUARTET_EXEC (8--11) THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC WORD_RULE;
      USE_THEN "next" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    HT_QUARTET_STEP_TAC THEN X86_STEPS_TAC HT_QUARTET_EXEC [8;9] THEN
    MP_TAC(SPECL [`p:byte`;`q:byte`;`r:byte`;`v:byte`] HT_FOUR_FIRST) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_CASES_TAC `ht_print(val(p:byte))` THENL
     [ALL_TAC;HT_QUARTET_HIT_TAC `p:byte` `1`] THEN
    ASM_CASES_TAC `ht_print(val(q:byte))` THENL
     [ALL_TAC;HT_QUARTET_HIT_TAC `q:byte` `2`] THEN
    ASM_CASES_TAC `ht_print(val(r:byte))` THENL
     [ALL_TAC;HT_QUARTET_HIT_TAC `r:byte` `3`] THEN
    SUBGOAL_THEN `~ht_print(val(v:byte))` ASSUME_TAC THENL
     [UNDISCH_TAC `~(ht_print(val(p:byte)) /\ ht_print(val(q:byte)) /\
                      ht_print(val(r:byte)) /\ ht_print(val(v:byte)))` THEN
      ASM_REWRITE_TAC[];HT_QUARTET_HIT_TAC `v:byte` `4`]]);;

let ht_quartet_spec = subst [`ht_quartet_mc`,`ht_record_mc`] ht_record_spec;;

let HT_QUARTET_SUBROUTINE = prove
 (ht_quartet_spec,
  REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_take_record;ht_take_line;ht_record_result;ht_bind;LENGTH;ht_input] THEN
    REPEAT STRIP_TAC THEN X86_SIM_TAC HT_QUARTET_EXEC (1--8);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:byte`;`t:byte list`] THEN DISCH_THEN(K ALL_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[HT_FRAME_RECORD] THEN ENSURES_SEQUENCE_TAC `pc + 6`
   `\s. read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
        read RDI s = a /\ read (memory :> bytes8 a) s = h /\
        read RCX s = a /\ read RDX s = word(LENGTH(CONS (h:byte) t)) /\
        ht_input s a (CONS h t)` THEN CONJ_TAC THENL
   [REWRITE_TAC[HT_INPUT_CONS;ht_input] THEN X86_SIM_TAC HT_QUARTET_EXEC [1;2];
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]` THEN
    CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0]
      (SPECL [`CONS (h:byte) t`;`a:int64`;`0`;`h:byte`] HT_QUARTET_LOOP)) THEN
    ASM_REWRITE_TAC[]]);;

(* The call at driver offset 27 uses 144 bytes inside the dispatch
   region. The pushed return address and scratch word must miss it. *)
let ht_quartet_at = new_definition
 `ht_quartet_at pc stack s <=>
    bytes_loaded s (word(pc+1012)) ht_quartet_mc /\
    nonoverlapping (word_sub stack (word 16):int64,16) (word(pc+1012),144)`;;

let HT_QUARTET_CALL_TAC exec =
  MP_TAC (TWEAK_PC_OFFSET (SPECL
    [`bs:byte list`;`a:int64`;`pc + 1012`;`word_sub stack (word 8):int64`;`word(pc+32):int64`]
    (REWRITE_RULE[ht_input] HT_QUARTET_SUBROUTINE))) THEN
  REWRITE_TAC[fst HT_QUARTET_EXEC;C_ARGUMENTS;SOME_FLAGS;ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV RIP_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN X86_BIGSTEP_TAC exec "s4" THENL
   [ASM_REWRITE_TAC[bytes_loaded;fst HT_QUARTET_EXEC];ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV));;
