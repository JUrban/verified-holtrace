(* The native entry frame is exactly the one used by RQ_PROGRAM.
   It consists of a return address, two data values and a sentinel. *)
needs "../../proof/rq_files.ml";;

let rq_initial = new_definition
 `rq_initial gs files = [RQAtom 0;rq_bytes gs;rq_files files;RQAtom 0]`;;

let rq_four = new_definition
 `rq_four m p a b = rq_alloc (rq_alloc m p (word 0) a) (p+16) b (word 0)`;;

let RQ_FOUR = prove
 (`!m p a b. p+32 <= 2 EXP 64 ==>
    rq_writes p (p+32) m (rq_four m p a b) /\
    rq_get (rq_four m p a b) p = word 0 /\
    rq_get (rq_four m p a b) (p+8) = a /\
    rq_get (rq_four m p a b) (p+16) = b /\
    rq_get (rq_four m p a b) (p+24) = word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rq_four] THEN
  let u = `rq_alloc m p (word 0) a` in
  SUBGOAL_THEN `p+16 <= 2 EXP 64 /\ (p+16)+16 <= 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`m:int64->byte`;`p:num`;`word 0:int64`;`a:int64`] RQ_ALLOC_GET) THEN
  MP_TAC (SPECL [u;`p+16`;`b:int64`;`word 0:int64`] RQ_ALLOC_GET) THEN
  MP_TAC (SPECL [u;`p+16`;`b:int64`;`word 0:int64`] RQ_ALLOC_FRAME) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `(p+16)+16=p+32`;ARITH_RULE `(p+16)+8=p+24`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC u THEN
    CONJ_TAC THEN MATCH_MP_TAC RQ_FRAME_WIDEN THENL
     [MAP_EVERY EXISTS_TAC [`p:num`;`p+16`] THEN ASM_SIMP_TAC[RQ_ALLOC_FRAME] THEN ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`p+16`;`p+32`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    TRANS_TAC EQ_TRANS `rq_get (rq_alloc m p (word 0) a) p` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RQ_FRAME_GET;ASM_REWRITE_TAC[]] THEN
    MAP_EVERY EXISTS_TAC [`p+16`;`p+32`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    TRANS_TAC EQ_TRANS `rq_get (rq_alloc m p (word 0) a) (p+8)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RQ_FRAME_GET;ASM_REWRITE_TAC[]] THEN
    MAP_EVERY EXISTS_TAC [`p+16`;`p+32`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let RQ_INITIAL = prove
 (`!m l d h p a b gs files. l <= h /\ EVEN h /\ h <= p /\ p+32 = d /\
    d <= 2 EXP 63 /\ rq_rep m l h (rq_bytes gs) a /\ rq_rep m l h (rq_files files) b
    ==> rq_writes l d m (rq_four m p a b) /\
        rq_state l d (rq_four m p a b) h p (rq_initial gs files)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`m:int64->byte`;`p:num`;`a:int64`;`b:int64`] RQ_FOUR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`p:num`;`p+32`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`m:int64->byte`;`rq_four m p a b`;`l:num`;`h:num`;`p:num`;`p+32`] RQ_SCRATCH) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC ORELSE (ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);DISCH_TAC] THEN
  ASM_SIMP_TAC[rq_state;rq_initial;LENGTH;rq_stacked;rq_rep;ARITH;
    ARITH_RULE `(p+8)+16=p+24`;ARITH_RULE `(p+8)+8=p+16`;ARITH_RULE `(p+16)+8=p+24`]);;

let RQ_ENTER = prove
 (`!pc z stk l d t c m n h p i k a b x y gs files post.
    rq_permit pc z stk l d t c m (rq_runs c n 6 (rq_initial gs files)) post /\
    n < 2 EXP 64 /\ l <= h /\ EVEN h /\ h <= d /\
    rq_rep m l h (rq_bytes gs) a /\ rq_rep m l h (rq_files files) x
    ==> rq_at pc (word(pc+121)) z stk m (word d) t (word n) (word h) p i k a b x y post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rq_permit]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  SUBGOAL_THEN `h+32 < 2 EXP 64 /\ d < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 121 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `32 <= d /\ 24 <= d /\ 16 <= d /\ 8 <= d` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 134 THEN
  REWRITE_TAC[ARITH_RULE `a+24=(a+16)+8`;GSYM rq_alloc;GSYM rq_four] THEN
  MP_TAC (SPECL [`m:int64->byte`;`l:num`;`d:num`;`h:num`;`d-32`;`a:int64`;`x:int64`;
    `gs:byte list`;`files:(byte list)list`] RQ_INITIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  let next = SPECL [`n:num`;`pc:num`;`z:int64#int64#int64#int64`;`stk:int64`;
    `l:num`;`d:num`;`t:int64`;`c:num->num#num#num`;`rq_four m (d-32) a x`;`h:num`;
    `d-32`;`6`;`rq_initial gs files`;`post:x86state->bool`] RQ_LOOP in
  MP_TAC next THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `6 < 2 EXP 64`] THEN
    MATCH_MP_TAC RQ_PERMIT_KEEP THEN
    MAP_EVERY EXISTS_TAC [`m:int64->byte`;`rq_runs c n 6 (rq_initial gs files)`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN (MATCH_ACCEPT_TAC o REWRITE_RULE[rq_run])]);;

let RQ_BODY = prove
 (`!pc z stk l d t c m n p f gs files k a b post.
    rq_permit pc z stk l d t c m (rq_runs c n 6 (rq_initial gs files)) post /\
    n < 2 EXP 64 /\ EVEN l /\ l <= d /\ LENGTH files < 2 EXP 64 /\
    rq_inputs l d m f gs files
    ==> rq_at pc (word(pc+24)) z stk m (word d) t (word n) (word l) p
           (word_add f (word(16*LENGTH files))) k a b (word 0) (word(LENGTH files)) post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rq_permit]) THEN
  MP_TAC (SPECL [`REVERSE(files:(byte list)list)`;`[]:(byte list)list`] RQ_FILES) THEN
  REWRITE_TAC[REVERSE_REVERSE;APPEND_NIL;LENGTH_REVERSE;rq_files] THEN
  DISCH_THEN MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`;`gs:byte list`] THEN
  ASM_REWRITE_TAC[LE_REFL;rq_rep;ARITH_RULE `2*0 < 2 EXP 64`;MULT_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RQ_ENTER THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`c:num->num#num#num`;`gs:byte list`;`files:(byte list)list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_PERMIT_KEEP THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`rq_runs c n 6 (rq_initial gs files)`] THEN
  ASM_REWRITE_TAC[]);;
