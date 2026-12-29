(* The file-conversion loops run backwards. The suffix already built
   is a closed value in the immutable heap. The input need only be
   readable outside the writable arena. *)
needs "../../proof/rq_loop.ml";;

let rq_bytes = new_recursive_definition list_RECURSION
 `(rq_bytes [] = RQAtom 0) /\
  (rq_bytes (CONS (b:byte) bs) = RQPair (RQAtom(val b)) (rq_bytes bs))`;;
let rq_files = new_recursive_definition list_RECURSION
 `(rq_files [] = RQAtom 0) /\
  (rq_files (CONS bs files) = RQPair (rq_bytes bs) (rq_files files))`;;

let rq_buffer = new_definition
 `rq_buffer m a bs <=> !j. j < LENGTH bs ==>
     read (bytes8 (word_add (a:int64) (word j))) (m:int64->byte) = EL j bs`;;

let RQ_BUFFER_TAIL = prove
 (`!m a bs b. rq_buffer m a (APPEND bs [b]) ==>
     rq_buffer m a bs /\ read (bytes8 (word_add a (word(LENGTH bs)))) m = b`,
  REWRITE_TAC[rq_buffer;LENGTH_APPEND;LENGTH;EL_APPEND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[]];
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH(bs:byte list)`) THEN
    REWRITE_TAC[LT_REFL;SUB_REFL;EL;HD;ARITH_RULE `a < a+SUC 0`]]);;

let RQ_BYTE_ZX = prove
 (`!b:byte. word_zx (word_zx b:int32):int64 = word(val b)`,
  REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32] THEN GEN_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let RQ_BYTE_REP = prove
 (`!m l h (b:byte). rq_rep m l h (RQAtom(val b)) (word(val b+val b))`,
  REWRITE_TAC[rq_rep;MULT_2] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let RQ_APPEND_WRITES = prove
 (`!l d m h a b. l <= h /\ h+16 <= d /\ d <= 2 EXP 63
      ==> rq_writes l d m (rq_alloc m h a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RQ_FRAME_WIDEN THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`h+16`] THEN REPEAT CONJ_TAC THEN
  TRY (MATCH_MP_TAC RQ_ALLOC_FRAME) THEN ASM_ARITH_TAC);;

let RQ_BYTES = prove
 (`!bs tail pc z stk l d t m n h p i k a x y post.
    rq_guard pc z stk l d m post /\ l <= h /\ EVEN h /\ h <= d /\
    LENGTH bs < 2 EXP 64 /\ rq_rep m l h (rq_bytes tail) a /\
    (!u. rq_writes l d m u ==> rq_buffer u k (REVERSE bs)) /\
    (!u g b q. rq_writes h d m u /\ h <= g /\ EVEN g /\ g <= d /\
               rq_rep u l g (rq_bytes (APPEND (REVERSE bs) tail)) b
      ==> rq_at pc (word(pc+79)) z stk u (word d) t n (word g) q i k b (word 0) x y post)
    ==> rq_at pc (word(pc+33)) z stk m (word d) t n (word h) p i k a
              (word (LENGTH bs)) x y post`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;REVERSE;APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    RQ_NATIVE_TAC 33 THEN REWRITE_TAC[VAL_WORD_0] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RQ_FRAME_REFL;LE_REFL];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:byte`;`bs:byte list`] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[LENGTH;REVERSE;GSYM APPEND_ASSOC;APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  SUBGOAL_THEN `h+16 < 2 EXP 64 /\ d < 2 EXP 64 /\ 1 <= SUC(LENGTH(bs:byte list))`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 33 THEN REWRITE_TAC[NOT_SUC] THEN
  RQ_NATIVE_TAC 38 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `h+16 <= d` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `read (bytes8(word_add k (word(LENGTH(bs:byte list))))) (m:int64->byte) = c`
    ASSUME_TAC THENL
   [MP_TAC (SPECL [`m:int64->byte`;`k:int64`;`REVERSE(bs:byte list)`;`c:byte`] RQ_BUFFER_TAIL) THEN
    REWRITE_TAC[LENGTH_REVERSE] THEN ASM_MESON_TAC[RQ_FRAME_REFL];ALL_TAC] THEN
  RQ_NATIVE_TAC 51 THEN ASM_REWRITE_TAC[SUC_SUB1;RQ_BYTE_ZX;GSYM WORD_ADD;GSYM rq_alloc] THEN
  let u = `rq_alloc m h (word(val (c:byte)+val c)) a` in
  SUBGOAL_THEN (mk_comb(`rq_writes l d m`,u)) ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_APPEND_WRITES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih -> MATCH_MP_TAC(SPEC `CONS (c:byte) tail` ih)) THEN
  EXISTS_TAC `l:num` THEN REWRITE_TAC[rq_bytes] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RQ_GUARD_KEEP THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC;ASM_REWRITE_TAC[EVEN_ADD;ARITH];ASM_ARITH_TAC;ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_ALLOC THEN ASM_REWRITE_TAC[RQ_BYTE_REP] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[RQ_BUFFER_TAIL;RQ_FRAME_JOIN];
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC u THEN CONJ_TAC THENL
       [MATCH_MP_TAC RQ_APPEND_WRITES THEN ASM_REWRITE_TAC[LE_REFL];
        MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`h+16`;`d:num`] THEN
        ASM_REWRITE_TAC[LE_REFL;LE_ADD]];
      ASM_ARITH_TAC]]);;
