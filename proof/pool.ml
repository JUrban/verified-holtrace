(* An append-only dictionary of exact 64-bit keys. Logical lists are
   newest first. The bucket selector is arbitrary, even constant. *)
needs "../../proof/find.ml";;

let ht_records = new_recursive_definition list_RECURSION
 `(ht_records [] = []) /\
  (ht_records (CONS (k:int64) ks) = CONS (LENGTH ks,k) (ht_records ks))`;;

let ht_bucket = new_definition
 `ht_bucket (hash:int64->num) ks d =
    FILTER (\p. hash(SND p) = d) (ht_records ks)`;;

let ht_id = new_definition
 `ht_id hash ks k = ht_find (ht_bucket hash ks (hash k)) k`;;

let ht_canonical = new_definition
 `ht_canonical ks <=>
    !i j k. MEM (i,k) (ht_records ks) /\ MEM (j,k) (ht_records ks) ==> i = j`;;

let HT_RECORD_BOUND = prove
 (`!ks i k. MEM (i,k) (ht_records ks) ==> i < LENGTH ks`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_records;LENGTH;MEM;PAIR_EQ] THEN
  REPEAT STRIP_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[LT;LT_TRANS]]);;

let HT_RECORD_KEY = prove
 (`!ks k. (?i. MEM (i,k) (ht_records ks)) <=> MEM k ks`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_records;MEM;PAIR_EQ] THEN ASM_MESON_TAC[]);;

let HT_RECORD_UNIQUE = prove
 (`!ks i k l. MEM (i,k) (ht_records ks) /\ MEM (i,l) (ht_records ks) ==> k = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_records;MEM;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_RECORD_BOUND;LT_REFL]);;

let HT_BUCKET = prove
 (`!hash ks d i k. MEM (i,k) (ht_bucket hash ks d) <=>
     hash k = d /\ MEM (i,k) (ht_records ks)`,
  REWRITE_TAC[ht_bucket;MEM_FILTER]);;

let HT_BUCKET_BOUNDS = prove
 (`!hash ks d. LENGTH ks <= 2 EXP 60 ==>
    ALL (\p. FST p < 2 EXP 60) (ht_bucket hash ks d)`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM;HT_BUCKET] THEN
  MESON_TAC[HT_RECORD_BOUND;LTE_TRANS]);;

let HT_ID_MISS = prove
 (`!hash ks k. ht_id hash ks k = 0 <=> ~MEM k ks`,
  REWRITE_TAC[ht_id;HT_FIND_ZERO;HT_BUCKET;HT_RECORD_KEY]);;

let HT_ID_HIT = prove
 (`!hash ks k i. ht_id hash ks k = SUC i ==> MEM (i,k) (ht_records ks)`,
  REWRITE_TAC[ht_id] THEN MESON_TAC[HT_FIND_HIT;HT_BUCKET]);;

let HT_ID_EXACT = prove
 (`!hash ks k i. ht_canonical ks ==>
     (ht_id hash ks k = SUC i <=> MEM (i,k) (ht_records ks))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_canonical] THEN DISCH_TAC THEN
  EQ_TAC THENL [MESON_TAC[HT_ID_HIT];ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC (SPEC `ht_id hash ks k` num_CASES) THEN
  ASM_MESON_TAC[HT_ID_MISS;HT_ID_HIT;HT_RECORD_KEY]);;


let HT_CANONICAL = prove
 (`ht_canonical [] /\
   (!ks k. ht_canonical (CONS k ks) <=> ~MEM k ks /\ ht_canonical ks)`,
  REWRITE_TAC[ht_canonical;ht_records;MEM;PAIR_EQ] THEN
  MESON_TAC[HT_RECORD_BOUND;HT_RECORD_KEY;LT_REFL]);;

let HT_ID_BOUND = prove
 (`!hash ks k. ht_id hash ks k <= LENGTH ks`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `ht_id hash ks k` num_CASES) THEN
  MESON_TAC[HT_ID_HIT;HT_RECORD_BOUND;LE_0;LE_SUC_LT]);;

let ht_intern = new_definition
 `ht_intern hash cap ks k =
     let j = ht_id hash ks k in
     if j = 0 then
       if LENGTH ks < cap then SOME(CONS k ks,SUC(LENGTH ks)) else NONE
     else SOME(ks,j)`;;

let HT_INTERN_FULL = prove
 (`!hash cap ks k. ht_intern hash cap ks k = NONE <=>
     ~MEM k ks /\ cap <= LENGTH ks`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN ASM_ARITH_TAC);;

let HT_INTERN = prove
 (`!hash cap ks k ks' id.
    ht_canonical ks /\ LENGTH ks <= cap /\ ht_intern hash cap ks k = SOME(ks',id) ==>
    ht_canonical ks' /\ LENGTH ks' <= cap /\
    (!i x. MEM (i,x) (ht_records ks) ==> MEM (i,x) (ht_records ks')) /\
    (?i. id = SUC i /\ MEM (i,k) (ht_records ks'))`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (fun th ->
    if is_eq(concl th) && rhs(concl th) = `id:num` then SUBST_ALL_TAC(SYM th)
    else failwith "id") THEN
  FIRST_X_ASSUM (fun th ->
    if is_eq(concl th) && rhs(concl th) = `ks':int64 list` then SUBST_ALL_TAC(SYM th)
    else failwith "ks") THEN
  ASM_REWRITE_TAC[HT_CANONICAL;ht_records;MEM;PAIR_EQ;LENGTH] THEN
  ASM_MESON_TAC[HT_ID_EXACT;HT_RECORD_KEY;LE_SUC_LT]);;

let HT_INTERN_STABLE = prove
 (`!hash cap ks k ks' id x.
    ht_canonical ks /\ LENGTH ks <= cap /\ ht_intern hash cap ks k = SOME(ks',id) /\
    MEM x ks ==> ht_id hash ks' x = ht_id hash ks x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM HT_RECORD_KEY] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[HT_INTERN;HT_ID_EXACT]);;


let HT_DICTIONARY = prove
 (`!hash ks base k pc stack ra.
    ht_canonical ks /\ LENGTH ks <= 2 EXP 60 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_find_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(ht_head (ht_bucket hash ks (hash k)));k] s /\
           ht_chain base (ht_bucket hash ks (hash k)) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (val(read RAX s) = 0 <=> ~MEM k ks) /\
           (!i. val(read RAX s) = SUC i <=> MEM (i,k) (ht_records ks)))
      (MAYCHANGE [RIP;RSP;RAX;RCX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         read RAX s = word(ht_id hash ks k)` THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ht_id hash ks k < 2 EXP 64` ASSUME_TAC THENL
     [MP_TAC(SPECL [`hash:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN
      ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64;HT_ID_MISS;HT_ID_EXACT];
    REWRITE_TAC[ht_id] THEN MATCH_MP_TAC HT_FIND_SUBROUTINE THEN
    MATCH_MP_TAC HT_BUCKET_BOUNDS THEN ASM_REWRITE_TAC[]]);;

let HT_BUCKET_CONS = prove
 (`!hash k ks d. ht_bucket hash (CONS k ks) d =
    if hash k = d then CONS (LENGTH ks,k) (ht_bucket hash ks d)
    else ht_bucket hash ks d`,
  REWRITE_TAC[ht_bucket;ht_records;FILTER]);;
