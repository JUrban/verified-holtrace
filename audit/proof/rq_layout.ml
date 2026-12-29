(* The caller supplies raw address/length descriptors. These are
   ordinary byte arrays, without a requirement on syntax or content.
   The native stack has sixteen writable bytes below the return word.
   The arena can be empty, and need not be zero-filled. *)
needs "../../proof/rq_start.ml";;

let rq_outside = new_definition
 `rq_outside l d a n <=> a+n <= 2 EXP 64 /\ (a+n <= l \/ d <= a)`;;

let rq_static = new_definition
 `rq_static l d s a n <=>
   rq_outside l d a n /\ rq_outside s (s+16) a n`;;

let rq_layout = new_definition
 `rq_layout pc s l d t f m gs files <=>
    EVEN l /\ l <= d /\ d <= 2 EXP 63 /\
    s+24 < 2 EXP 64 /\ rq_outside l d s 24 /\
    rq_static l d s pc 940 /\ rq_static l d s t (8*9775) /\
    rq_static l d s f (16*(LENGTH files+1)) /\
    (!i. i <= LENGTH files ==>
       let bs = EL i (CONS gs files) in
       let a = rq_get m (f+16*i) in
       val(rq_get m ((f+16*i)+8)) = LENGTH bs /\
       rq_static l d s (val a) (LENGTH bs) /\ rq_buffer m a bs)`;;

let rq_save = new_definition
 `rq_save m s x y = rq_put (rq_put m (s+8) x) s y`;;

let RQ_SAVE_WRITES = prove
 (`!m s x y. s+24 < 2 EXP 64 ==> rq_writes s (s+16) m (rq_save m s x y)`,
  REWRITE_TAC[rq_save] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_FRAME_JOIN THEN
  EXISTS_TAC `rq_put m (s+8) x` THEN CONJ_TAC THEN MATCH_MP_TAC RQ_FRAME_PUT THEN ASM_ARITH_TAC);;

let RQ_STATIC_PART = prove
 (`!l d s a n b k. rq_static l d s a n /\ a <= b /\ b+k <= a+n
   ==> rq_static l d s b k`,
  REWRITE_TAC[rq_static;rq_outside] THEN ARITH_TAC);;

let RQ_STATIC_READ = prove
 (`!l d s a n m x y u. rq_static l d s a n /\ s+24 < 2 EXP 64 /\
    rq_writes l d (rq_save m s x y) u
    ==> read (bytes(word a,n)) u = read (bytes(word a,n)) m`,
  REWRITE_TAC[rq_static;rq_outside] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`m:int64->byte`;`s:num`;`x:int64`;`y:int64`] RQ_SAVE_WRITES) THEN
  REWRITE_TAC[rq_writes] THEN ASM_MESON_TAC[rq_writes]);;

let RQ_STATIC_GET = prove
 (`!l d s a m x y u. rq_static l d s a 8 /\ s+24 < 2 EXP 64 /\
    rq_writes l d (rq_save m s x y) u
    ==> rq_get u a = rq_get m a`,
  REWRITE_TAC[rq_get;bytes64;READ_COMPONENT_COMPOSE] THEN MESON_TAC[RQ_STATIC_READ]);;

let RQ_STATIC_BUFFER = prove
 (`!l d s bs m x y u a. rq_static l d s (val a) (LENGTH bs) /\ s+24 < 2 EXP 64 /\
    rq_writes l d (rq_save m s x y) u /\ rq_buffer m a bs
    ==> rq_buffer u a bs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_buffer] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(word(val(a:int64)+j),1)) (u:int64->byte) =
                read (bytes(word(val a+j),1)) (m:int64->byte)` MP_TAC THENL
   [MATCH_MP_TAC RQ_STATIC_READ THEN MAP_EVERY EXISTS_TAC
      [`l:num`;`d:num`;`s:num`;`x:int64`;`y:int64`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RQ_STATIC_PART THEN MAP_EVERY EXISTS_TAC [`val(a:int64)`;`LENGTH(bs:byte list)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[WORD_ADD;WORD_VAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[bytes8;READ_COMPONENT_COMPOSE]]);;

let RQ_INPUTS = prove
 (`!pc s l d t f m gs files x y. rq_layout pc s l d t f m gs files ==>
      rq_inputs l d (rq_save m s x y) (word f) gs files`,
  REWRITE_TAC[rq_layout;rq_inputs;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`u:int64->byte`;`i:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rq_get u (f+16*i) = rq_get m (f+16*i) /\
                rq_get u ((f+16*i)+8) = rq_get m ((f+16*i)+8)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RQ_STATIC_GET THEN MAP_EVERY EXISTS_TAC
      [`l:num`;`d:num`;`s:num`;`x:int64`;`y:int64`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_STATIC_PART THEN
    MAP_EVERY EXISTS_TAC [`f:num`;`16*(LENGTH(files:(byte list)list)+1)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[rq_descriptor;GSYM WORD_ADD;GSYM rq_get] THEN
  let bound = ISPEC `rq_get m ((f+16*i)+8)` VAL_BOUND in
  REPEAT CONJ_TAC THENL
   [MP_TAC bound THEN ASM_REWRITE_TAC[DIMINDEX_64];
    ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    MP_TAC bound THEN ASM_REWRITE_TAC[DIMINDEX_64] THEN SIMP_TAC[RQ_VAL];
    X_GEN_TAC `r:int64->byte` THEN DISCH_TAC THEN MATCH_MP_TAC RQ_STATIC_BUFFER THEN
    MAP_EVERY EXISTS_TAC [`l:num`;`d:num`;`s:num`;`m:int64->byte`;`x:int64`;`y:int64`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC `u:int64->byte` THEN
    ASM_REWRITE_TAC[]]);;

let RQ_TABLE = prove
 (`!l d s t m x y c u. rq_static l d s t (8*9775) /\ s+24 < 2 EXP 64 /\
         rq_table c (word t) m /\ rq_writes l d (rq_save m s x y) u
       ==> rq_table c (word t) u`,
  REWRITE_TAC[rq_table] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  SUBGOAL_THEN `!a. t <= a /\ a+2 <= t+8*9775 ==>
     read (bytes16 (word a)) (u:int64->byte) = read (bytes16 (word a)) (m:int64->byte)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[bytes16;READ_COMPONENT_COMPOSE] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RQ_STATIC_READ THEN MAP_EVERY EXISTS_TAC
      [`l:num`;`d:num`;`s:num`;`x:int64`;`y:int64`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_STATIC_PART THEN
    MAP_EVERY EXISTS_TAC [`t:num`;`8*9775`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?op k j. (c:num->num#num#num) i = (op,k,j)`
    (X_CHOOSE_THEN `op:num` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `j:num` SUBST1_TAC))) THENL
   [MESON_TAC[PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `t <= t+8*i /\ (t+8*i)+2 <= t+8*9775 /\
    t <= t+8*i+2 /\ (t+8*i+2)+2 <= t+8*9775 /\
    t <= t+8*i+4 /\ (t+8*i+4)+2 <= t+8*9775` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[rq_row;GSYM WORD_ADD]]);;

let RQ_SAVED = prove
 (`!l d s m x y u. rq_outside l d s 24 /\ s+24 < 2 EXP 64 /\
                   rq_writes l d (rq_save m s x y) u
     ==> rq_get u s = y /\ rq_get u (s+8) = x /\ rq_get u (s+16) = rq_get m (s+16)`,
  REWRITE_TAC[rq_outside] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a. s <= a /\ a+8 <= s+24 ==> rq_get u a = rq_get (rq_save m s x y) a`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RQ_FRAME_GET THEN
    MAP_EVERY EXISTS_TAC [`l:num`;`d:num`] THEN REPEAT CONJ_TAC THEN
    TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `s+8 <= s+24 /\ (s+8)+8 <= s+24 /\ (s+16)+8 <= s+24`
     STRIP_ASSUME_TAC THENL [ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL;LE_ADD] THEN CONJ_TAC THENL
   [REWRITE_TAC[rq_save;RQ_PUT_GET];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rq_save] THEN TRANS_TAC EQ_TRANS `rq_get (rq_put m (s+8) x) (s+8)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RQ_PUT_AWAY THEN ASM_ARITH_TAC;REWRITE_TAC[RQ_PUT_GET]];
    MATCH_MP_TAC RQ_FRAME_GET THEN MAP_EVERY EXISTS_TAC [`s:num`;`s+16`] THEN
    REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC RQ_SAVE_WRITES) THEN ASM_ARITH_TAC]);;
