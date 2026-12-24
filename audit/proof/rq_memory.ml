(* The native arena is one ordinary, nonwrapping interval. The heap
   below h is immutable. The stack above p is contiguous. A block can
   also write into the free gap, e.g. for the comparison work list. *)
needs "../../proof/rq_x86.ml";;

let rq_get = new_definition
 `rq_get (m:int64->byte) a = read (bytes64 (word a)) m`;;
let rq_put = new_definition
 `rq_put (m:int64->byte) a w = write (bytes64 (word a)) w m`;;

let rq_writes = new_definition
 `rq_writes l h (m:int64->byte) (u:int64->byte) <=>
    !a n. a+n <= 2 EXP 64 /\ (a+n <= l \/ h <= a)
          ==> read (bytes(word a,n)) u = read (bytes(word a,n)) m`;;

let RQ_FRAME_REFL = prove
 (`!l h m. rq_writes l h m m`,REWRITE_TAC[rq_writes]);;
let RQ_FRAME_JOIN = prove
 (`!l h m u r. rq_writes l h m u /\ rq_writes l h u r ==> rq_writes l h m r`,
  REWRITE_TAC[rq_writes] THEN MESON_TAC[]);;
let RQ_FRAME_WIDEN = prove
 (`!l h m u a b. rq_writes a b m u /\ l <= a /\ b <= h ==> rq_writes l h m u`,
  REWRITE_TAC[rq_writes] THEN MESON_TAC[LE_TRANS]);;

let RQ_DISJOINT = prove
 (`!a b i j. a+i <= 2 EXP 64 /\ b+j <= 2 EXP 64 /\ (a+i <= b \/ b+j <= a)
            ==> nonoverlapping (word a:int64,i) (word b,j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping;DIMINDEX_64;VAL_WORD;
    NONOVERLAPPING_MODULO_LMOD;NONOVERLAPPING_MODULO_RMOD] THEN
  DISCH_TAC THEN MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN ASM_ARITH_TAC);;

let RQ_FRAME_PUT = prove
 (`!l h m a v. l <= a /\ a+8 <= h /\ h <= 2 EXP 64
             ==> rq_writes l h m (rq_put m a v)`,
  REWRITE_TAC[rq_writes;rq_put] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a':num`;`n:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word a':int64,n) (word a,8)` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_DISJOINT THEN ASM_ARITH_TAC; READ_OVER_WRITE_ORTHOGONAL_TAC]);;

let RQ_FRAME_GET = prove
 (`!l h m u a. rq_writes l h m u /\ a+8 <= 2 EXP 64 /\ (a+8 <= l \/ h <= a)
             ==> rq_get u a = rq_get m a`,
  REWRITE_TAC[rq_get;rq_writes;bytes64;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let RQ_PUT_GET = prove
 (`!m a v. rq_get (rq_put m a v) a = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_get;rq_put] THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC);;

let RQ_PUT_AWAY = prove
 (`!m a b v. a+8 <= 2 EXP 64 /\ b+8 <= 2 EXP 64 /\ (a+8 <= b \/ b+8 <= a)
             ==> rq_get (rq_put m a v) b = rq_get m b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RQ_FRAME_GET THEN
  MAP_EVERY EXISTS_TAC [`a:num`;`a+8`] THEN
  ASM_SIMP_TAC[RQ_FRAME_PUT;LE_REFL] THEN ASM_ARITH_TAC);;

let rq_same = new_definition
 `rq_same l h m u <=> !a. l <= a /\ a+8 <= h ==> rq_get u a = rq_get m a`;;

let RQ_SAME = prove
 (`!l h m u i j. rq_writes i j m u /\ h <= 2 EXP 64 /\ (h <= i \/ j <= l)
    ==> rq_same l h m u`,
  REWRITE_TAC[rq_same] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC RQ_FRAME_GET THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`j:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let rq_rep = new_recursive_definition rq_data_RECURSION
 `(rq_rep m l h (RQAtom n) w <=> 2*n < 2 EXP 64 /\ w = word(2*n)) /\
  (rq_rep m l h (RQPair x y) w <=>
    ?a. EVEN a /\ l <= a /\ a+16 <= h /\ w = word(a+1) /\
        rq_rep m l h x (rq_get m a) /\ rq_rep m l h y (rq_get m (a+8)))`;;

let RQ_REP_KEEP = prove
 (`!v m l h u h' w. rq_rep m l h v w /\ rq_same l h m u /\ h <= h'
                     ==> rq_rep u l h' v w`,
  MATCH_MP_TAC rq_data_INDUCT THEN REWRITE_TAC[rq_rep;rq_same] THEN
  CONJ_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `a+8 <= h /\ l <= a+8 /\ (a+8)+8 <= h /\ a+16 <= h'` STRIP_ASSUME_TAC
   THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let RQ_ATOM_REP = prove
 (`!m l h n. n < 2 EXP 63 ==> rq_rep m l h (RQAtom n) (word(2*n))`,
  REWRITE_TAC[rq_rep] THEN ARITH_TAC);;

let RQ_TAG = prove
 (`!v m l h w. rq_rep m l h v w /\ h <= 2 EXP 64
    ==> (ODD(val w) <=> rq_node v)`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `v:rq_data` (cases "rq_data")) THEN
  REWRITE_TAC[rq_rep;rq_node] THEN REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64] THEN REWRITE_TAC[ODD_MULT;ARITH];
    SUBGOAL_THEN `a+1 < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64] THEN ASM_REWRITE_TAC[GSYM NOT_EVEN;EVEN_ADD;ARITH]]);;

let RQ_ATOM_VALUE = prove
 (`!m l h n w. rq_rep m l h (RQAtom n) w ==> val w = 2*n`,
  SIMP_TAC[rq_rep;VAL_WORD;DIMINDEX_64;MOD_LT]);;

let RQ_PAIR_VALUE = prove
 (`!m l h x y w. rq_rep m l h (RQPair x y) w /\ h <= 2 EXP 64
    ==> rq_rep m l h x (rq_get m (val w - 1)) /\
        rq_rep m l h y (rq_get m (val w + 7))`,
  REWRITE_TAC[rq_rep] THEN REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `val(w:int64) = a+1` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[ADD_SUB;ARITH_RULE `(a+1)+7=a+8`]]);;

let RQ_REP_UNIQUE = prove
 (`!v v' m l h w. h <= 2 EXP 64 /\ rq_rep m l h v w /\ rq_rep m l h v' w
                  ==> v = v'`,
  MATCH_MP_TAC rq_data_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC;REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `v':rq_data` (cases "rq_data")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RQ_DATA_INJ] THENL
   [ASM_MESON_TAC[RQ_ATOM_VALUE;ARITH_RULE `2*a = 2*b ==> a=b`];
    ASM_MESON_TAC[RQ_TAG;rq_node];ASM_MESON_TAC[RQ_TAG;rq_node];
    ASM_MESON_TAC[RQ_PAIR_VALUE]]);;

let rq_stacked = new_recursive_definition list_RECURSION
 `(rq_stacked m l h p [] <=> T) /\
  (rq_stacked m l h p (CONS v vs) <=>
   rq_rep m l h v (rq_get m p) /\ rq_stacked m l h (p+8) vs)`;;

let RQ_STACK_KEEP = prove
 (`!vs m l h p u h'. rq_stacked m l h p vs /\ h <= h' /\
      rq_same l h m u /\ rq_same p (p+8*LENGTH vs) m u
      ==> rq_stacked u l h' p vs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[rq_stacked;LENGTH] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `p+8*SUC n=p+8+8*n`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `rq_get u p = rq_get m p` SUBST1_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[rq_same]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      ASM_MESON_TAC[RQ_REP_KEEP]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h':num`] THEN
    ASM_REWRITE_TAC[rq_same] THEN RULE_ASSUM_TAC(REWRITE_RULE[rq_same]) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let RQ_STACK_GET = prove
 (`!vs m l h p i. rq_stacked m l h p vs /\ i < LENGTH vs
     ==> rq_rep m l h (EL i vs) (rq_get m (p+8*i))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ARITH_RULE `~(i < 0)`;rq_stacked] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[EL;HD;TL;LT_SUC;MULT_CLAUSES;ADD_CLAUSES;
              ADD_ASSOC;ARITH_RULE `(p+8*i)+8=(p+8)+8*i`] THEN ASM_MESON_TAC[]);;

let RQ_STACK_DROP = prove
 (`!k vs m l h p. rq_stacked m l h p vs /\ k <= LENGTH vs
     ==> rq_stacked m l h (p+8*k) (rq_drop k vs) /\
         LENGTH(rq_drop k vs) = LENGTH vs - k`,
  INDUCT_TAC THENL [REWRITE_TAC[rq_drop;MULT_CLAUSES;ADD_CLAUSES;SUB_0] THEN MESON_TAC[];ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ARITH_RULE `~(SUC n <= 0)`;LE_SUC;rq_stacked;rq_drop;TL;
       MULT_CLAUSES;ADD_ASSOC;ARITH_RULE `(p+8*i)+8=(p+8)+8*i`;ARITH_RULE `SUC a - SUC b = a-b`] THEN ASM_MESON_TAC[]);;

let RQ_STACK_PUT = prove
 (`!m l h p v w vs.
     rq_rep m l h v w /\ rq_stacked m l h (p+8) vs /\
     h <= p /\ (p+8)+8*LENGTH vs <= 2 EXP 64
     ==> rq_stacked (rq_put m p w) l h p (CONS v vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rq_stacked;RQ_PUT_GET] THEN
  SUBGOAL_THEN `rq_writes p (p+8) m (rq_put m p w)` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_PUT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RQ_REP_KEEP; MATCH_MP_TAC RQ_STACK_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC RQ_SAME THEN
  MAP_EVERY EXISTS_TAC [`p:num`;`p+8`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let rq_alloc = new_definition
 `rq_alloc m h a b = rq_put (rq_put m h a) (h+8) b`;;

let RQ_ALLOC_FRAME = prove
 (`!m h a b. h+16 <= 2 EXP 64 ==> rq_writes h (h+16) m (rq_alloc m h a b)`,
  REWRITE_TAC[rq_alloc] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_FRAME_JOIN THEN
  EXISTS_TAC `rq_put m h a` THEN CONJ_TAC THEN MATCH_MP_TAC RQ_FRAME_PUT THEN ASM_ARITH_TAC);;

let RQ_ALLOC = prove
 (`!m l h x y a b.
     rq_rep m l h x a /\ rq_rep m l h y b /\ EVEN h /\ l <= h /\ h+16 <= 2 EXP 64
     ==> rq_rep (rq_alloc m h a b) l (h+16) (RQPair x y) (word(h+1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rq_rep] THEN EXISTS_TAC `h:num` THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  SUBGOAL_THEN `rq_get (rq_alloc m h a b) h = a /\ rq_get (rq_alloc m h a b) (h+8) = b`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rq_alloc;RQ_PUT_GET] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `rq_get (rq_put m h a) h` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RQ_PUT_AWAY THEN ASM_ARITH_TAC;REWRITE_TAC[RQ_PUT_GET]];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC RQ_REP_KEEP THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
  ASM_REWRITE_TAC[LE_ADD] THEN MATCH_MP_TAC RQ_SAME THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`h+16`] THEN ASM_SIMP_TAC[RQ_ALLOC_FRAME] THEN ASM_ARITH_TAC);;
