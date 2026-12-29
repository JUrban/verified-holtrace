(* The next VM instruction is entered with arbitrary scratch registers.
   The continuation for rejection is available at every block, including
   after writes to the free part of the arena. *)
needs "../../proof/rq_blocks.ml";;
needs "../../proof/rq_memory.ml";;

let rq_finish = new_definition
 `rq_finish pc z stk m r post <=>
    !e t n h p i k b x y. rq_at pc (word(pc+414)) z stk m e t n h p i k r b x y post`;;

let rq_guard = new_definition
 `rq_guard pc z stk l d m post <=>
    d <= 2 EXP 63 /\ pc+940 <= 2 EXP 64 /\ (pc+940 <= l \/ d <= pc) /\
    (!u. rq_writes l d m u ==> rq_finish pc z stk u (word 0) post)`;;

let rq_state = new_definition
 `rq_state l d m h p vs <=>
   l <= h /\ EVEN h /\ h <= p /\ p+8*LENGTH vs = d /\ rq_stacked m l h p vs`;;

let rq_run = new_definition
 `rq_run pc z stk d t m n h p i post <=>
    !k a b x y. rq_at pc (word(pc+167)) z stk m (word d) t (word n)
                      (word h) (word p) (word i) k a b x y post`;;

let rq_next = new_definition
 `rq_next pc z stk l d t m n i vs post <=>
   !u h p. rq_writes l d m u /\ rq_state l d u h p vs
            ==> rq_run pc z stk d t u n h p i post`;;

let RQ_GUARD_LIMIT = prove
 (`!pc z stk l d m post. rq_guard pc z stk l d m post ==> d <= 2 EXP 63`,
  SIMP_TAC[rq_guard]);;

let RQ_GUARD_SEP = prove
 (`!pc z stk l d m post. rq_guard pc z stk l d m post ==>
    !a. l <= a /\ a+8 <= d ==> nonoverlapping (word a:int64,8) (word pc,940)`,
  REWRITE_TAC[rq_guard] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC RQ_DISJOINT THEN ASM_ARITH_TAC);;

let RQ_GUARD_KEEP = prove
 (`!pc z stk l d m post u. rq_guard pc z stk l d m post /\ rq_writes l d m u
    ==> rq_guard pc z stk l d u post`,
  REWRITE_TAC[rq_guard] THEN MESON_TAC[RQ_FRAME_JOIN]);;

let RQ_GUARD_BAD = prove
 (`!pc z stk l d m post. rq_guard pc z stk l d m post ==>
    !e t n h p i k a b x y. rq_at pc (word(pc+412)) z stk m e t n h p i k a b x y post`,
  REWRITE_TAC[rq_guard;rq_finish] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC (RQ_BLOCK 412) THEN ASM_MESON_TAC[RQ_FRAME_REFL]);;

let RQ_NEXT_KEEP = prove
 (`!pc z stk l d t m n i vs post u.
     rq_next pc z stk l d t m n i vs post /\ rq_writes l d m u
     ==> rq_next pc z stk l d t u n i vs post`,
  REWRITE_TAC[rq_next] THEN MESON_TAC[RQ_FRAME_JOIN]);;

let RQ_NEXT_RUN = prove
 (`!pc z stk l d t m n i vs post.
    rq_next pc z stk l d t m n i vs post ==>
    !h p k a b x y. rq_state l d m h p vs
      ==> rq_at pc (word(pc+167)) z stk m (word d) t (word n)
            (word h) (word p) (word i) k a b x y post`,
  REWRITE_TAC[rq_next;rq_run] THEN MESON_TAC[RQ_FRAME_REFL]);;

let RQ_NEXT_PUT = prove
 (`!pc z stk l d t m n i v vs post.
    rq_next pc z stk l d t m n i (CONS v vs) post ==>
    !h p w k a b x y.
      l <= h /\ EVEN h /\ h <= p /\ (p+8)+8*LENGTH vs = d /\ d <= 2 EXP 63 /\
      rq_rep m l h v w /\ rq_stacked m l h (p+8) vs
      ==> rq_at pc (word(pc+167)) z stk (rq_put m p w) (word d) t (word n)
            (word h) (word p) (word i) k a b x y post`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rq_writes l d m (rq_put m p w)` ASSUME_TAC THENL
   [MATCH_MP_TAC RQ_FRAME_PUT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o MATCH_MP RQ_NEXT_KEEP o
    C CONJ (ASSUME `rq_writes l d m (rq_put m p w)`)) THEN
  DISCH_THEN (MATCH_MP_TAC o MATCH_MP RQ_NEXT_RUN) THEN
  REWRITE_TAC[rq_state;LENGTH] THEN REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN TRY (MATCH_MP_TAC RQ_STACK_PUT) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
