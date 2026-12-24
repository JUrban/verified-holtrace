(* Interpret the three exits of the close dispatcher. *)
needs "../outer-proof/close.ml";;

let HT_CLOSE_FREE_KEY = prove
 (`!named types nodes v j k t.
     ht_codes named /\ ht_codes types /\ ht_codes nodes /\
     ht_lkey named types nodes k t /\ named j v /\ 0 < j /\ j < 2 EXP 31 ==>
     (k = word_shl (word j) 31 <=> t = HLeaf(HFree v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_lkey named types nodes (word_shl (word j) 31) (HLeaf(HFree v))`
    ASSUME_TAC THENL
   [REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`0`;`j:num`;`0`] THEN
    ASM_REWRITE_TAC[ht_lshape;ht_lref_shape;ht_pack;MULT_CLAUSES;ADD_CLAUSES] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN CONV_TAC WORD_RULE;
    ASM_MESON_TAC[HT_LKEY_DECODE;HT_LKEY_ENCODE]]);;

let ht_close_shape_spec =
 `!named types nodes k t. ht_lkey named types nodes k t ==>
    (if 2 <= val(word_ushr k 62)
     then (?f x a b. t = HApp f x /\ nodes a f /\ nodes b x /\
                     a < 2 EXP 31 /\ b < 2 EXP 31 /\ k = ht_pack 2 a b) \/
          (?ty x a b. t = HLam ty x /\ types a ty /\ nodes b x /\
                      a < 2 EXP 31 /\ b < 2 EXP 31 /\ k = ht_pack 3 a b)
     else !v d. ht_close v d t = if t = HLeaf(HFree v) then HLeaf(HBound d) else t)`;;


let HT_CLOSE_SHAPE = prove
 (ht_close_shape_spec,
  REWRITE_TAC[ht_lkey] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))))))) THEN
  ASM_SIMP_TAC[HT_UNPACK] THEN
  STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_local_INJ;ht_local_DISTINCT;ht_close;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[UNWIND_THM1;UNWIND_THM2] THENL
   [STRUCT_CASES_TAC (ISPEC `a':ht_local_ref` (cases "ht_local_ref")) THEN
    REWRITE_TAC[ht_close_ref;ht_local_ref_DISTINCT;ht_local_ref_INJ] THEN
    REPEAT GEN_TAC THEN TRY COND_CASES_TAC THEN REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`a0:ht_local`;`a1:ht_local`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 31 = 2147483648`)];
    MAP_EVERY EXISTS_TAC [`a0:type`;`a1:ht_local`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 31 = 2147483648`)]]);;

let ht_close_ready = new_definition
 `ht_close_ready pc stack ra i j v d n named types nodes t s <=>
    ht_close_finish stack ra (word 0) s \/
    ht_close_finish stack ra i s /\ ht_close v d t = t \/
    (read RIP s = word(pc+225) /\ read RSP s = stack /\
     ht_lkey named types nodes (read RSI s) (ht_close v d t) /\
     word_zx (read RDX s) = ht_free_mask (ht_named_id named) (ht_close v d t)) \/
    (read RIP s = word(pc+84) /\ read RSP s = stack /\
     read RDX s = word j /\ ~(n:int64 = word 0) /\
     ((?f x a b. t = HApp f x /\ nodes a f /\ nodes b x /\
                 a < 2 EXP 31 /\ b < 2 EXP 31 /\
                 read RAX s = ht_pack 2 a b /\ read R10 s = word 2) \/
      (?ty x a b. t = HLam ty x /\ types a ty /\ nodes b x /\
                  a < 2 EXP 31 /\ b < 2 EXP 31 /\
                  read RAX s = ht_pack 3 a b /\ read R10 s = word 3)))`;;

let ht_close_ready_spec =
 `!pc stack ra p i j v d n fuel k named types nodes t s.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    named j v /\ 0 < j /\ j < 2 EXP 31 /\ d < 2 EXP 31 /\
    ht_lkey named types nodes k t /\
    ht_close_branch pc stack ra p i (word j) (word d) n fuel
      (ht_free_mask (ht_named_id named) t) k s
    ==> ht_close_ready pc stack ra i j v d n named types nodes t s`;;


let ht_close_ready_tac branch ready skip masks =
  (REPEAT GEN_TAC THEN REWRITE_TAC[branch;ready] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
   (fun th -> if is_cond(concl th) then MP_TAC th else ASSUME_TAC th)) THEN
  SUBGOAL_THEN `val(word j:int64) = ht_named_id named v` SUBST1_TAC THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`j:num`;`v:term`] HT_NAMED_ID) THEN
    ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`t:ht_local`;`ht_named_id named`;`v:term`;`d:num`] skip) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`k:int64`;`t:ht_local`] HT_CLOSE_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[HT_UNPACK;ARITH_RULE `2 < 4`;ARITH_RULE `3 < 4`] THENL
     [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`f:ht_local`;`x:ht_local`;`a:num`;`b:num`];
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ty:type`;`x:ht_local`;`a:num`;`b:num`]] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`v:term`;`j:num`;`k:int64`;`t:ht_local`] HT_CLOSE_FREE_KEY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN STRIP_TAC THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC([ht_close;ht_close_ref;ht_ref_mask;WORD_ZX_0] @ masks) THEN
      REWRITE_TAC[ht_lkey] THEN MAP_EVERY EXISTS_TAC [`0`;`0`;`d:num`] THEN
      ASM_REWRITE_TAC[ht_pack;ht_lshape;ht_lref_shape;MULT_CLAUSES;ADD_CLAUSES] THEN ARITH_TAC;
      DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[]]]);;

let HT_CLOSE_READY = prove
 (ht_close_ready_spec,ht_close_ready_tac ht_close_branch ht_close_ready HT_MASK_SKIP [ht_free_mask]);;
