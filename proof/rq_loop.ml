(* The native fetch loop. Its induction hypothesis is private to the
   proof. Each successful path consumes a tick even at halt. *)
needs "../../proof/rq_dispatch.ml";;

let rq_row = new_definition
 `rq_row t (m:int64->byte) i (op,k,j) <=>
   op < 65536 /\ k < 65536 /\ j < 65536 /\
   read (bytes16 (word_add t (word(8*i)))) m = word op /\
   read (bytes16 (word_add t (word(8*i+2)))) m = word k /\
   read (bytes16 (word_add t (word(8*i+4)))) m = word j`;;

let rq_table = new_definition
 `rq_table c t m <=> !i. i < 9466 ==> rq_row t m i (c i)`;;

let rq_permit = new_definition
 `rq_permit pc z stk l d t c m results post <=>
    rq_guard pc z stk l d m post /\
    (!u. rq_writes l d m u ==>
       rq_table c t u /\
       (!a b. results (RQPair (RQAtom a) b) /\ 2*a < 2 EXP 64
              ==> rq_finish pc z stk u (word(a+1)) post))`;;

let RQ_PERMIT_KEEP = prove
 (`!pc z stk l d t c m results post u results'.
    rq_permit pc z stk l d t c m results post /\
    rq_writes l d m u /\ (!v. results' v ==> results v)
    ==> rq_permit pc z stk l d t c u results' post`,
  REWRITE_TAC[rq_permit] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RQ_GUARD_KEEP];ALL_TAC] THEN
  X_GEN_TAC `s:int64->byte` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `s:int64->byte`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RQ_FRAME_JOIN];ASM_MESON_TAC[]]);;

let RQ_WIDEN = prove
 (`!v. v < 65536 ==> word_zx (word_zx (word v:int16):int32):int64 = word v`,
  SIMP_TAC[WORD_ZX_WORD;DIMINDEX_16;DIMINDEX_32;ARITH;MOD_LT;
    ARITH_RULE `v < 65536 ==> v < 4294967296`]);;

let RQ_LOOKUP = prove
 (`!pc z stk d t m n h p i k a b x y op arg j post.
     i < 9466 /\ rq_row t m i (op,arg,j) /\
     rq_at pc (word(pc+rq_target op)) z stk m (word d) t n (word h) (word p)
        (word j) (word arg) (rq_get m p) (rq_get m (p+8)) (word op) y post
     ==> rq_at pc (word(pc+218)) z stk m (word d) t n (word h) (word p)
        (word i) k a b x y post`,
  REWRITE_TAC[rq_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 218 THEN ASM_SIMP_TAC[RQ_WIDEN] THEN MATCH_MP_TAC RQ_DISPATCH THEN
  ASM_REWRITE_TAC[]);;

let rq_can = new_definition
 `rq_can n <=>
   !pc z stk l d t c m h p i vs post.
     n < 2 EXP 64 /\ i < 2 EXP 64 /\ rq_state l d m h p vs /\
     rq_permit pc z stk l d t c m (rq_runs c n i vs) post
     ==> rq_run pc z stk d t m n h p i post`;;

let RQ_DESTINATION = prove
 (`!op k j m l h v w vs a.
   k < 65536 /\ j < 65536 /\ rq_rep m l h w a
   ==> FST(rq_step (op,k,j) (CONS v (CONS w vs))) < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rq_nat w < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC (ISPEC `w:rq_data` (cases "rq_data")) THEN
    DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[rq_rep]) THEN REWRITE_TAC[rq_nat] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[rq_step;LET_DEF;LET_END_DEF;HD;TL] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[FST]) THEN ASM_ARITH_TAC);;

let RQ_ADVANCE = prove
 (`!pc z stk l d t c m n i op k j vs post.
   rq_can n /\ n < 2 EXP 64 /\ c i = (op,k,j) /\ ~(op = 0) /\ op <= 17 /\
   FST(rq_step (op,k,j) vs) < 2 EXP 64 /\
   rq_permit pc z stk l d t c m (rq_runs c (SUC n) i vs) post
   ==> rq_next pc z stk l d t m n (FST(rq_step (op,k,j) vs))
         (SND(rq_step (op,k,j) vs)) post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rq_next] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[rq_can] (ASSUME `rq_can n`)) THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`c:num->num#num#num`;`SND(rq_step (op,k,j) vs)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_PERMIT_KEEP THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`rq_runs c (SUC n) i vs`] THEN
  ASM_REWRITE_TAC[rq_runs;FST]);;

let RQ_DO = prove
 (`!pc z stk l d t c m n h p i v w vs post op k j y.
    rq_can n /\ n < 2 EXP 64 /\ c i = (op,k,j) /\ rq_row t m i (op,k,j) /\
    rq_state l d m h p (CONS v (CONS w vs)) /\ h+16 <= p /\
    rq_permit pc z stk l d t c m (rq_runs c (SUC n) i (CONS v (CONS w vs))) post
    ==> rq_at pc (word(pc+rq_target op)) z stk m (word d) t (word n)
             (word h) (word p) (word j) (word k)
             (rq_get m p) (rq_get m (p+8)) (word op) y post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_row] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_row")) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rq_permit]) THEN
  MATCH_MP_TAC RQ_OPERATION THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`v:rq_data`;`w:rq_data`;`vs:rq_data list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o CONJUNCT2 o REWRITE_RULE[rq_permit] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_permit")) THEN
    DISCH_THEN (MP_TAC o CONJUNCT2 o C MATCH_MP
       (SPECL [`l:num`;`d:num`;`m:int64->byte`] RQ_FRAME_REFL) o SPEC `m:int64->byte`) THEN
    DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `r:rq_data` THEN
    ASM_REWRITE_TAC[rq_runs;HD;FST] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC RQ_ADVANCE THEN
    MAP_EVERY EXISTS_TAC [`c:num->num#num#num`;`i:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RQ_DESTINATION THEN
    MAP_EVERY EXISTS_TAC [`m:int64->byte`;`l:num`;`h:num`;`rq_get m (p+8)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[rq_state;rq_stacked]]);;

let RQ_AT_LEAST_TWO = prove
 (`!l d m h p vs. rq_state l d m h p vs /\ p+16 <= d
    ==> ?v w ws. vs = CONS v (CONS w ws)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_state] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `vs:rq_data list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `a:rq_data` (X_CHOOSE_THEN `ts:rq_data list` SUBST_ALL_TAC))) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPEC `ts:rq_data list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `b:rq_data` (X_CHOOSE_THEN `us:rq_data list` SUBST_ALL_TAC))) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;MESON_TAC[]]);;

let RQ_EXEC = prove
 (`!pc z stk l d t c m n h p i vs post k a b x y.
    rq_can n /\ n < 2 EXP 64 /\ i < 9466 /\
    rq_state l d m h p vs /\ h+16 <= p /\ p+16 <= d /\
    rq_permit pc z stk l d t c m (rq_runs c (SUC n) i vs) post
    ==> rq_at pc (word(pc+218)) z stk m (word d) t (word n)
             (word h) (word p) (word i) k a b x y post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?v w ws. vs = CONS (v:rq_data) (CONS w ws)`
    (X_CHOOSE_THEN `v:rq_data` (X_CHOOSE_THEN `w:rq_data`
      (X_CHOOSE_THEN `ws:rq_data list` SUBST_ALL_TAC))) THENL
   [ASM_MESON_TAC[RQ_AT_LEAST_TWO];ALL_TAC] THEN
  SUBGOAL_THEN `rq_row t m i ((c:num->num#num#num) i)` MP_TAC THENL
   [FIRST_ASSUM (MP_TAC o CONJUNCT2 o REWRITE_RULE[rq_permit] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_permit")) THEN
    DISCH_THEN(MP_TAC o SPEC `m:int64->byte`) THEN
    REWRITE_TAC[RQ_FRAME_REFL;rq_table] THEN MESON_TAC[ASSUME `i < 9466`];ALL_TAC] THEN
  SUBGOAL_THEN `?op arg j. (c:num->num#num#num) i = (op,arg,j)`
    (X_CHOOSE_THEN `op:num` (X_CHOOSE_THEN `arg:num` (X_CHOOSE_THEN `j:num` ASSUME_TAC))) THENL
   [REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC RQ_LOOKUP THEN
  MAP_EVERY EXISTS_TAC [`op:num`;`arg:num`;`j:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RQ_DO THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`c:num->num#num#num`;`i:num`;`v:rq_data`;`w:rq_data`;
                        `ws:rq_data list`] THEN ASM_REWRITE_TAC[]);;

let RQ_CAN = prove
 (`!n. rq_can n`,
  INDUCT_TAC THEN REWRITE_TAC[rq_can;rq_run] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rq_permit]) THENL
   [RQ_NATIVE_TAC 167 THEN REWRITE_TAC[VAL_WORD_0] THEN RQ_BAD_TAC;ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_state] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_state")) THEN
  SUBGOAL_THEN `h+16 < 2 EXP 64 /\ p+16 < 2 EXP 64 /\ p < 2 EXP 64 /\
                d < 2 EXP 64 /\ n < 2 EXP 64 /\ 1 <= SUC n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 167 THEN REWRITE_TAC[NOT_SUC] THEN
  RQ_NATIVE_TAC 176 THEN REWRITE_TAC[SUC_SUB1] THEN
  COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 192 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 205 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  MATCH_MP_TAC RQ_EXEC THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`c:num->num#num#num`;`vs:rq_data list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_LOOP = REWRITE_RULE[rq_can] RQ_CAN;;
