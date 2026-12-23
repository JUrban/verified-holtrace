(* The equality routine traverses two immutable trees. It can stop at
   equal pointers, and otherwise saves the right children before visiting
   the left children. Its private work stack occupies [r,p). *)
needs "../../proof/rq_op.ml";;

let rq_resume = new_definition
 `rq_resume pc z stk d t m n h p i k r q post <=>
    (!u a b y. rq_writes r p m u /\ q
       ==> rq_at pc (word(pc+890)) z stk u (word d) t n (word h) (word p)
                 i k a b (word r) y post) /\
    (!u a b x y. rq_writes r p m u /\ ~q
       ==> rq_at pc (word(pc+924)) z stk u (word d) t n (word h) (word p)
                 i k a b x y post)`;;

let rq_compare = new_definition
 `rq_compare v <=>
    !w pc z stk l d t m n h p i k r a b y post.
      rq_guard pc z stk l d m post /\ l <= h /\ h <= r /\ r <= p /\ p <= d /\
      rq_rep m l h v a /\ rq_rep m l h w b /\
      rq_resume pc z stk d t m n h p i k r (v = w) post
      ==> rq_at pc (word(pc+834)) z stk m (word d) t n (word h) (word p)
                i k a b (word r) y post`;;

let RQ_COMPARE_EQUAL = prove
 (`!pc z stk d t m n h p i k r q post.
   rq_resume pc z stk d t m n h p i k r q post ==>
   !a b y. q ==> rq_at pc (word(pc+890)) z stk m (word d) t n (word h)
                       (word p) i k a b (word r) y post`,
  REWRITE_TAC[rq_resume] THEN MESON_TAC[RQ_FRAME_REFL]);;
let RQ_COMPARE_UNEQUAL = prove
 (`!pc z stk d t m n h p i k r q post.
   rq_resume pc z stk d t m n h p i k r q post ==>
   !a b x y. ~q ==> rq_at pc (word(pc+924)) z stk m (word d) t n (word h)
                       (word p) i k a b x y post`,
  REWRITE_TAC[rq_resume] THEN MESON_TAC[RQ_FRAME_REFL]);;

let RQ_RESUME_LATER = prove
 (`!pc z stk d t m n h p i k r q q' post u.
    rq_resume pc z stk d t m n h p i k r q post /\
    rq_writes r p m u /\ (q <=> q')
    ==> rq_resume pc z stk d t u n h p i k r q' post`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_resume] THEN STRIP_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[RQ_FRAME_JOIN]);;

let RQ_ALLOC_GET = prove
 (`!m r a b. r+16 <= 2 EXP 64 ==>
    rq_get (rq_alloc m r a b) r = a /\ rq_get (rq_alloc m r a b) (r+8) = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rq_alloc;RQ_PUT_GET] THEN
  TRANS_TAC EQ_TRANS `rq_get (rq_put m r a) r` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RQ_PUT_AWAY THEN ASM_ARITH_TAC;REWRITE_TAC[RQ_PUT_GET]]);;

let RQ_SCRATCH = prove
 (`!m u l h r p. h <= r /\ r <= p /\ p <= 2 EXP 64 /\
    rq_writes r p m u ==>
    (!v w. rq_rep m l h v w ==> rq_rep u l h v w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RQ_REP_KEEP THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC RQ_SAME THEN MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_COMPARE_SAVE = prove
 (`!pc z stk l d t m n h p i k r a b y post.
    rq_guard pc z stk l d m post /\ l <= h /\ h <= r /\ r+16 <= p /\ p <= d /\
    a+16 <= h /\ b+16 <= h /\
    (!y'. rq_at pc (word(pc+834)) z stk
         (rq_alloc m r (rq_get m (a+8)) (rq_get m (b+8)))
         (word d) t n (word h) (word p) i k (rq_get m a) (rq_get m b) (word(r+16)) y' post)
    ==> rq_at pc (word(pc+861)) z stk m (word d) t n (word h) (word p)
              i k (word(a+1)) (word(b+1)) (word r) y post`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  RQ_NATIVE_TAC 861 THEN
  REWRITE_TAC[WORD_SUB_ADD;ARITH_RULE `(a+1)+7=a+8`;GSYM rq_get] THEN
  SUBGOAL_THEN `!m' w j u. j+8 <= h /\ r <= u /\ u+8 <= p ==>
                  rq_get (rq_put m' u w) j = rq_get m' j` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RQ_PUT_AWAY THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a+8 <= h /\ b+8 <= h /\ (b+8)+8 <= h /\
                r+8 <= p /\ (r+8)+8 <= p /\ r <= r+8` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL;GSYM rq_alloc]);;

let RQ_SCRATCH_JOIN = prove
 (`!r p m a b u. r+16 <= p /\ p <= 2 EXP 64 /\
    rq_writes (r+16) p (rq_alloc m r a b) u
    ==> rq_writes r p m u /\ rq_get u r = a /\ rq_get u (r+8) = b`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_JOIN THEN EXISTS_TAC `rq_alloc m r a b` THEN
    CONJ_TAC THEN MATCH_MP_TAC RQ_FRAME_WIDEN THENL
     [MAP_EVERY EXISTS_TAC [`r:num`;`r+16`] THEN
      ASM_SIMP_TAC[LE_REFL;RQ_ALLOC_FRAME;ARITH_RULE
       `r+16 <= p /\ p <= 2 EXP 64 ==> r+16 <= 2 EXP 64`] THEN
      MATCH_MP_TAC RQ_ALLOC_FRAME THEN ASM_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`r+16`;`p:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    TRANS_TAC EQ_TRANS `rq_get (rq_alloc m r a b) r` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RQ_FRAME_GET THEN MAP_EVERY EXISTS_TAC [`r+16`;`p:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC (GEN_ALL (DISCH_ALL (CONJUNCT1(UNDISCH(SPEC_ALL RQ_ALLOC_GET))))) THEN
      ASM_ARITH_TAC];
    TRANS_TAC EQ_TRANS `rq_get (rq_alloc m r a b) (r+8)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RQ_FRAME_GET THEN MAP_EVERY EXISTS_TAC [`r+16`;`p:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC (GEN_ALL (DISCH_ALL (CONJUNCT2(UNDISCH(SPEC_ALL RQ_ALLOC_GET))))) THEN
      ASM_ARITH_TAC]]);;

let RQ_COMPARE_POP = prove
 (`!v w pc z stk l d t m n h p i k r a b q post.
   rq_compare v /\ rq_guard pc z stk l d m post /\ l <= h /\ h <= r /\ r+16 <= p /\ p <= d /\
   rq_rep m l h v a /\ rq_rep m l h w b /\
   rq_resume pc z stk d t m n h p i k r (q /\ v=w) post
   ==> rq_resume pc z stk d t (rq_alloc m r a b) n h p i k (r+16) q post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  SUBGOAL_THEN `p <= 2 EXP 64 /\ r+16 < 2 EXP 64 /\ h < 2 EXP 64 /\ ~(r+16=h)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[rq_resume] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`r:num`;`p:num`;`m:int64->byte`;`a:int64`;`b:int64`;`u:int64->byte`]
      RQ_SCRATCH_JOIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [RQ_NATIVE_TAC 890 THEN RQ_NATIVE_TAC 895 THEN
    ASM_REWRITE_TAC[WORD_SUB_ADD;GSYM WORD_ADD;GSYM rq_get] THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `w:rq_data` o REWRITE_RULE[rq_compare] o
       check (fun th -> concl th = `rq_compare v`)) THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RQ_GUARD_KEEP THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      MATCH_MP_TAC RQ_REP_KEEP THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
      ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC RQ_SAME THEN
      MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RQ_REP_KEEP THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
      ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC RQ_SAME THEN
      MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RQ_RESUME_LATER THEN
      MAP_EVERY EXISTS_TAC [`m:int64->byte`;`q /\ v=w:rq_data`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM (MATCH_ACCEPT_TAC o REWRITE_RULE[ASSUME `q:bool`])];
    FIRST_X_ASSUM (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[rq_resume] o
       check (fun th -> fst(dest_const(fst(strip_comb(concl th))))="rq_resume")) THEN
    ASM_REWRITE_TAC[]]);;

let RQ_COMPARE_PAIR = prove
 (`!v w v' w' pc z stk l d t m n h p i k r a b y post.
   rq_compare v /\ rq_compare w /\
   rq_guard pc z stk l d m post /\ l <= h /\ h <= r /\ r+16 <= p /\ p <= d /\
   rq_rep m l h (RQPair v w) a /\ rq_rep m l h (RQPair v' w') b /\
   rq_resume pc z stk d t m n h p i k r (RQPair v w = RQPair v' w') post
   ==> rq_at pc (word(pc+861)) z stk m (word d) t n (word h) (word p)
             i k a b (word r) y post`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rq_rep;RQ_DATA_INJ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_THEN `?a'. EVEN a' /\ l <= a' /\ a'+16 <= h /\ (a:int64) = word(a'+1) /\
                    rq_rep m l h v (rq_get m a') /\ rq_rep m l h w (rq_get m (a'+8))`
     (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_THEN `?b'. EVEN b' /\ l <= b' /\ b'+16 <= h /\ (b:int64) = word(b'+1) /\
                    rq_rep m l h v' (rq_get m b') /\ rq_rep m l h w' (rq_get m (b'+8))`
     (X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RQ_COMPARE_SAVE THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC (SPEC `v':rq_data` (REWRITE_RULE[rq_compare] (ASSUME `rq_compare v`))) THEN
  EXISTS_TAC `l:num` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  let c = `rq_alloc m r (rq_get m (s+8)) (rq_get m (u+8))` in
  SUBGOAL_THEN (mk_comb(`rq_writes r p m`,c)) ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`r:num`;`r+16`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC RQ_ALLOC_FRAME THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`m:int64->byte`;c;`l:num`;`h:num`;`r:num`;`p:num`] RQ_SCRATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RQ_GUARD_KEEP THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_COMPARE_POP THEN
    MAP_EVERY EXISTS_TAC [`w:rq_data`;`w':rq_data`;`l:num`] THEN ASM_REWRITE_TAC[]]);;

let RQ_COMPARE = prove
 (`!v. rq_compare v`,
  MATCH_MP_TAC rq_data_INDUCT THEN CONJ_TAC THENL
   [X_GEN_TAC `u:num`;
    MAP_EVERY X_GEN_TAC [`f:rq_data`;`g:rq_data`] THEN STRIP_TAC] THEN
  REWRITE_TAC[rq_compare] THEN GEN_TAC THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `j:num` SUBST1_TAC)
    (X_CHOOSE_THEN `f':rq_data` (X_CHOOSE_THEN `g':rq_data` SUBST1_TAC))
    (ISPEC `w:rq_data` (cases "rq_data")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  (SUBGOAL_THEN `h <= 2 EXP 64 /\ r+16 < 2 EXP 64 /\ p < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC]) THEN
  (RQ_NATIVE_TAC 834 THEN REWRITE_TAC[VAL_EQ] THEN COND_CASES_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP RQ_COMPARE_EQUAL) THEN
    MATCH_MP_TAC RQ_REP_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`m:int64->byte`;`l:num`;`h:num`;`b:int64`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `a:int64 = b`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  let tags =
    ASSUM_LIST (fun ths ->
      MAP_EVERY (fun th -> ASSUME_TAC (REWRITE_RULE[rq_node]
         (MATCH_MP RQ_TAG (CONJ th (ASSUME `h <= 2 EXP 64`)))))
       (filter (fun th -> can (check (fun s->s="rq_rep") o fst o dest_const o fst o strip_comb o concl) th) ths)) in
  tags THEN RQ_NATIVE_TAC 839 THEN ASM_REWRITE_TAC[RQ_TEST] THEN
  TRY (RQ_NATIVE_TAC 843 THEN ASM_REWRITE_TAC[RQ_TEST]) THEN
  TRY (FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP RQ_COMPARE_UNEQUAL) THEN
       REWRITE_TAC[RQ_DATA_DISTINCT;RQ_DATA_INJ] THEN
       RULE_ASSUM_TAC(REWRITE_RULE[rq_rep]) THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
  (RQ_NATIVE_TAC 848 THEN COND_CASES_TAC THENL [RQ_BAD_TAC;ALL_TAC]) THEN
  MATCH_MP_TAC RQ_COMPARE_PAIR THEN
  MAP_EVERY EXISTS_TAC [`f:rq_data`;`g:rq_data`;`f':rq_data`;`g':rq_data`;`l:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_COMPARE_RESULT = prove
 (`!pc z stk l d t m n h p k j vs q post.
   rq_guard pc z stk l d m post /\ l <= h /\ EVEN h /\ h <= p /\ (p+8)+8+8*LENGTH vs = d /\
   rq_stacked m l h ((p+8)+8) vs /\
   rq_next pc z stk l d t m n j (CONS (rq_bool q) vs) post
   ==> rq_resume pc z stk d t m (word n) h p (word j) (word k) h q post`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP RQ_GUARD_LIMIT) THEN
  REWRITE_TAC[rq_resume] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `rq_writes l d m u` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_WIDEN THEN MAP_EVERY EXISTS_TAC [`h:num`;`p:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC]) THEN
  FIRST_ASSUM (fun th -> ASSUME_TAC (MATCH_MP RQ_NEXT_KEEP
    (CONJ th (ASSUME `rq_writes l d m u`)))) THENL
   [RQ_NATIVE_TAC 890 THEN RQ_NATIVE_TAC 908;RQ_NATIVE_TAC 924] THEN
  RQ_PUT_TAC THEN
  TRY (ASM_REWRITE_TAC[rq_bool;rq_rep;ARITH] THEN NO_TAC) THEN
  MATCH_MP_TAC RQ_STACK_KEEP THEN MAP_EVERY EXISTS_TAC [`m:int64->byte`;`h:num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THEN
  MATCH_MP_TAC RQ_SAME THEN MAP_EVERY EXISTS_TAC [`h:num`;`p:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RQ_EQUAL_OP = prove
 (rq_op_goal 12,
  RQ_OP_START THEN RQ_NATIVE_TAC 691 THEN
  MATCH_MP_TAC (SPECL [`v:rq_data`;`w:rq_data`]
    (REWRITE_RULE[rq_compare] RQ_COMPARE)) THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[LE_REFL] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC RQ_COMPARE_RESULT THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`vs:rq_data list`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
