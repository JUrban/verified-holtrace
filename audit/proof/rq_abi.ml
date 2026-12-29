(* The six System V arguments are the file descriptors, proof count,
   arena bounds, instruction table and instruction budget. *)
needs "../../proof/rq_layout.ml";;

let rq_saved_regs = new_definition
 `rq_saved_regs s = read R12 s,read R13 s,read R14 s,read R15 s`;;

let rq_native_entry = new_definition
 `rq_native_entry pc r l d t f n gs files s <=>
    bytes_loaded s (word pc) rq_runtime_mc /\ read RIP s = word pc /\
    read RSP s = word (r+16) /\
    read RDI s = word f /\ read RSI s = word (LENGTH files) /\
    read RDX s = word l /\ read RCX s = word d /\
    read R8 s = word t /\ read R9 s = word n /\ n < 2 EXP 64 /\
    rq_layout pc r l d t f (read memory s) gs files`;;

let rq_restored = new_definition
 `rq_restored r l d s u <=>
    read RIP u = rq_get (read memory s) (r+16) /\ read RSP u = word(r+24) /\
    read RBX u = read RBX s /\ read RBP u = read RBP s /\
    rq_saved_regs u = rq_saved_regs s /\
    rq_writes l d (rq_save (read memory s) r (read RBX s) (read RBP s)) (read memory u)`;;

let RQ_FINISH = prove
 (`!pc r l d s u v Q.
    rq_outside l d r 24 /\ r+24 < 2 EXP 64 /\
    rq_writes l d (rq_save (read memory s) r (read RBX s) (read RBP s)) u /\ Q v
    ==> rq_finish pc (rq_saved_regs s) (word r) u v
          (\s'. Q(read RAX s') /\ rq_restored r l d s s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`l:num`;`d:num`;`r:num`;`read memory s`;`read RBX s`;`read RBP s`;
                 `u:int64->byte`] RQ_SAVED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[rq_finish] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC(RQ_BLOCK 414) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM rq_get;rq_at;rq_saved_regs;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[rq_restored;rq_saved_regs]);;

let RQ_PERMIT = prove
 (`!pc r l d t f s gs files c H Q.
    rq_layout pc r l d t f (read memory s) gs files /\
    rq_table c (word t) (read memory s) /\ Q (word 0) /\
    (!a b. H (RQPair (RQAtom a) b) /\ 2*a < 2 EXP 64 ==> Q (word(a+1)))
    ==> rq_permit pc (rq_saved_regs s) (word r) l d (word t) c
          (rq_save (read memory s) r (read RBX s) (read RBP s)) H
          (\s'. Q(read RAX s') /\ rq_restored r l d s s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_layout] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_layout")) THEN
  REWRITE_TAC[rq_permit;rq_guard] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `pc+940 <= 2 EXP 64 /\ (pc+940 <= l \/ d <= pc)`
      (CONJUNCTS_THEN ASSUME_TAC) THENL
     [ASM_MESON_TAC[rq_static;rq_outside];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_FINISH THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RQ_TABLE THEN MAP_EVERY EXISTS_TAC
       [`l:num`;`d:num`;`r:num`;`read memory s`;`read RBX s`;`read RBP s`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_FINISH THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `b:rq_data` THEN ASM_REWRITE_TAC[]]]);;

let RQ_NATIVE_CALL = prove
 (`!pc r l d t f n gs files c s Q.
    rq_native_entry pc r l d t f n gs files s /\ rq_table c (word t) (read memory s) /\
    Q (word 0) /\
    (!a b. rq_runs c n 6 (rq_initial gs files) (RQPair (RQAtom a) b) /\ 2*a < 2 EXP 64
           ==> Q(word(a+1)))
    ==> eventually x86 (\u. Q(read RAX u) /\ rq_restored r l d s u) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_native_entry] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rq_at pc (word(pc+0)) (rq_saved_regs s) (word(r+16)) (read memory s)
       (word l) (read R10 s) (word n) (word f) (word(LENGTH(files:(byte list)list)))
       (read R11 s) (word t) (read RAX s) (word d) (read RBX s) (read RBP s)
       (\u. Q(read RAX u) /\ rq_restored r l d s u)` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN (MP_TAC o SPEC `s:x86state` o REWRITE_RULE[rq_at;ADD_CLAUSES]) THEN
    ASM_REWRITE_TAC[rq_saved_regs;FST;SND]] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[rq_layout] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_layout")) THEN
  SUBGOAL_THEN `pc+940 <= 2 EXP 64 /\ (pc+940 <= r \/ r+16 <= pc) /\
       f+16*(LENGTH(files:(byte list)list)+1) <= 2 EXP 64`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC (ASSUME `rq_static l d r pc 940`) THEN
    MP_TAC (ASSUME `rq_static l d r f (16*(LENGTH(files:(byte list)list)+1))`) THEN
    REWRITE_TAC[rq_static;rq_outside] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (RQ_BLOCK 0)) THEN
  REWRITE_TAC[ARITH_RULE `a+16=(a+8)+8`;WORD_SUB_ADD;
              WORD_SHL_WORD;ARITH_RULE `2 EXP 4=16`;GSYM rq_put;GSYM rq_save] THEN
  SUBGOAL_THEN `word_sub (word((r+8)+8):int64) (word 16) = word r` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(a+8)+8=a+16`;WORD_SUB_ADD];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC RQ_DISJOINT THEN ASM_ARITH_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC RQ_BODY THEN MAP_EVERY EXISTS_TAC [`c:num->num#num#num`;`gs:byte list`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RQ_PERMIT THEN MAP_EVERY EXISTS_TAC
      [`f:num`;`gs:byte list`;`files:(byte list)list`] THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_INPUTS THEN MAP_EVERY EXISTS_TAC [`pc:num`;`t:num`] THEN ASM_REWRITE_TAC[]]);;

let RQ_RUNTIME = prove
 (`!pc r l d t f n gs files c.
    ensures x86
      (\s. rq_native_entry pc r l d t f n gs files s /\ rq_table c (word t) (read memory s))
      (\s. read RAX s = word 0 \/
           ?a b. read RAX s = word(a+1) /\ 2*a < 2 EXP 64 /\
                 rq_runs c n 6 (rq_initial gs files) (RQPair (RQAtom a) b))
      (rq_restored r l d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`r:num`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;
      `gs:byte list`;`files:(byte list)list`;`c:num->num#num#num`;`s:x86state`;
      `\v:int64. v = word 0 \/ ?a b. v = word(a+1) /\ 2*a < 2 EXP 64 /\
                 rq_runs c n 6 (rq_initial gs files) (RQPair (RQAtom a) b)`] RQ_NATIVE_CALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[]);;
