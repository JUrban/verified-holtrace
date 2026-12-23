(* The descriptor at index 0 is the goals file. The others are proof
   files in input order. Neither list carries predecoded trace metadata. *)
needs "../../proof/rq_bytes.ml";;

let rq_descriptor = new_definition
 `rq_descriptor l d m f bs <=>
    LENGTH bs < 2 EXP 64 /\ read (bytes64 (word_add f (word 8))) m = word(LENGTH bs) /\
    (!u. rq_writes l d m u ==> rq_buffer u (read (bytes64 f) m) bs)`;;

let rq_inputs = new_definition
 `rq_inputs l d m f gs files <=>
    !u j. rq_writes l d m u /\ j <= LENGTH files ==>
      rq_descriptor l d u (word_add f (word(16*j))) (EL j (CONS gs files))`;;

let RQ_INPUT_SHORTEN = prove
 (`!l d m f gs fs b. rq_inputs l d m f gs (APPEND fs [b]) ==>
    rq_inputs l d m f gs fs /\
    rq_descriptor l d m (word_add f (word(16*SUC(LENGTH fs)))) b`,
  REWRITE_TAC[rq_inputs;LENGTH_APPEND;LENGTH;GSYM (CONJUNCT2 APPEND);EL_APPEND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL
       [`u:int64->byte`;`j:num`]) THEN
    SUBGOAL_THEN `j < SUC (LENGTH(fs:(byte list)list))` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_REWRITE_TAC[LENGTH] THEN ANTS_TAC THENL [ASM_ARITH_TAC;MESON_TAC[]]];
    FIRST_X_ASSUM (MP_TAC o SPECL [`m:int64->byte`;`SUC(LENGTH(fs:(byte list)list))`]) THEN
    REWRITE_TAC[RQ_FRAME_REFL;LENGTH;LT_REFL;SUB_REFL;EL;HD;TL] THEN
    ANTS_TAC THENL [ARITH_TAC;MESON_TAC[]]]);;

let RQ_INPUT_KEEP = prove
 (`!l d m f gs fs u. rq_inputs l d m f gs fs /\ rq_writes l d m u ==> rq_inputs l d u f gs fs`,
  REWRITE_TAC[rq_inputs] THEN MESON_TAC[RQ_FRAME_JOIN]);;

let RQ_READ_FILE = prove
 (`!pc z stk l d t m n h p i k a b x y bs post.
    rq_guard pc z stk l d m post /\ l <= h /\ EVEN h /\ h <= d /\
    rq_descriptor l d m i bs /\
    (!u g v q. rq_writes h d m u /\ h <= g /\ EVEN g /\ g <= d /\
               rq_rep u l g (rq_bytes bs) v
      ==> rq_at pc (word(pc+79)) z stk u (word d) t n (word g) q i
                (read (bytes64 i) m) v (word 0) x y post)
    ==> rq_at pc (word(pc+24)) z stk m (word d) t n (word h) p i k a b x y post`,
  REWRITE_TAC[rq_descriptor] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RQ_NATIVE_TAC 24 THEN
  MP_TAC (SPECL [`REVERSE(bs:byte list)`;`[]:byte list`] RQ_BYTES) THEN
  REWRITE_TAC[REVERSE_REVERSE;APPEND_NIL;LENGTH_REVERSE;rq_bytes] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[rq_rep;ARITH]);;

let RQ_FILES_KEEP = prove
 (`!l d m u h g bs x.
    rq_writes h d m u /\ rq_rep m l h (rq_files bs) x /\
    h <= g /\ g <= d /\ d <= 2 EXP 63
    ==> rq_rep u l g (rq_files bs) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_REP_KEEP THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_SAME THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`d:num`] THEN ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let RQ_BACK = prove
 (`!f:int64 n. word_sub (word_add f (word(16*SUC n))) (word 16) =
               word_add f (word(16*n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `16*SUC n=16*n+16`;WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

let RQ_FILES = prove
 (`!todo tail pc z stk l d t m n h p f gs k a b x post.
    rq_guard pc z stk l d m post /\ l <= h /\ EVEN h /\ h <= d /\
    LENGTH todo < 2 EXP 64 /\ rq_rep m l h (rq_files tail) x /\
    rq_inputs l d m f gs (REVERSE todo) /\
    (!u g v w q j. rq_writes l d m u /\ l <= g /\ EVEN g /\ g <= d /\
                   rq_rep u l g (rq_bytes gs) v /\
                   rq_rep u l g (rq_files (APPEND (REVERSE todo) tail)) w
       ==> rq_at pc (word(pc+121)) z stk u (word d) t n (word g) q f j v (word 0) w (word 0) post)
    ==> rq_at pc (word(pc+24)) z stk m (word d) t n (word h) p
             (word_add f (word(16*LENGTH todo))) k a b x (word(LENGTH todo)) post`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;REVERSE;APPEND;MULT_CLAUSES;WORD_ADD_0] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
    MATCH_MP_TAC RQ_READ_FILE THEN MAP_EVERY EXISTS_TAC [`l:num`;`gs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM (MP_TAC o SPECL [`m:int64->byte`;`0`] o REWRITE_RULE[rq_inputs] o
        check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_inputs")) THEN
      REWRITE_TAC[LE_0;EL;HD;RQ_FRAME_REFL;MULT_CLAUSES;WORD_ADD_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN RQ_NATIVE_TAC 79 THEN REWRITE_TAC[VAL_WORD_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`h:num`;`d:num`] THEN
        ASM_REWRITE_TAC[LE_REFL];ASM_ARITH_TAC;
        MATCH_MP_TAC RQ_FILES_KEEP THEN MAP_EVERY EXISTS_TAC
         [`d:num`;`m:int64->byte`;`h:num`] THEN ASM_REWRITE_TAC[]]];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`bs:byte list`;`fs:(byte list)list`] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[LENGTH;REVERSE;GSYM APPEND_ASSOC;APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LENGTH_REVERSE] o MATCH_MP RQ_INPUT_SHORTEN) THEN
  MATCH_MP_TAC RQ_READ_FILE THEN MAP_EVERY EXISTS_TAC [`l:num`;`bs:byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:int64->byte`;`g:num`;`v:int64`;`q:int64`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l <= g /\ g+16 < 2 EXP 64 /\ d < 2 EXP 64 /\
                1 <= SUC(LENGTH(fs:(byte list)list)) /\ LENGTH fs < 2 EXP 64`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `rq_writes l d m u` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`h:num`;`d:num`] THEN
    ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `rq_guard pc z stk l d u post` ASSUME_TAC THENL
   [ASM_MESON_TAC[RQ_GUARD_KEEP];ALL_TAC] THEN
  RQ_NATIVE_TAC 79 THEN REWRITE_TAC[NOT_SUC] THEN
  RQ_NATIVE_TAC 84 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC] THEN
  RQ_NATIVE_TAC 97 THEN REWRITE_TAC[RQ_BACK;SUC_SUB1;GSYM rq_alloc] THEN
  let c = `rq_alloc u g v x` in
  SUBGOAL_THEN (mk_comb(`rq_writes l d m`,c)) ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC `u:int64->byte` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RQ_APPEND_WRITES THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih -> MATCH_MP_TAC(SPEC `CONS (bs:byte list) tail` ih)) THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`gs:byte list`] THEN
  REWRITE_TAC[rq_files] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RQ_GUARD_KEEP THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC;ASM_REWRITE_TAC[EVEN_ADD;ARITH];ASM_ARITH_TAC;ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_ALLOC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RQ_FILES_KEEP THEN MAP_EVERY EXISTS_TAC
       [`d:num`;`m:int64->byte`;`h:num`] THEN ASM_REWRITE_TAC[];ASM_ARITH_TAC];
    MATCH_MP_TAC RQ_INPUT_KEEP THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC c THEN ASM_REWRITE_TAC[]]);;
