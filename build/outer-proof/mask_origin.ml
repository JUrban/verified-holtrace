(* The high half of R12 carries the original projection ID. R15
   retains its key until both recursive results are available. *)
needs "../outer-proof/mask_inspect.ml";;

let ht_mslot = new_definition
 `ht_mslot j i:int64 = word_or (word j) (word_shl (word i) 32)`;;

let HT_MSLOT = prove
 (`!j i. j < 2 EXP 31 /\ i < 2 EXP 31 ==>
    word_zx (word_zx (ht_mslot j i):int32):int64 = word j /\
    word_ushr (ht_mslot j i) 32 = word i /\
    val (word_ushr (ht_mslot j i) 32) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a < 2 EXP 31 ==>
    word_zx (word_zx (word a:int64):int32):int64 = word a /\ val(word a:int64) = a`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRY (ONCE_REWRITE_TAC[GSYM VAL_EQ]) THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a < 2 EXP 31 ==> a < 2 EXP 32 /\ a < 2 EXP 64`];
    ALL_TAC] THEN
  SUBGOAL_THEN `word_zx (word_zx (ht_mslot j i):int32):int64 = word j /\
                word_ushr (ht_mslot j i) 32 = word i` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ht_mslot] THEN
    MAP_EVERY (fun q -> ONCE_REWRITE_TAC[SYM (CONJUNCT1 (MP (SPEC q
      (ASSUME `!a. a < 2 EXP 31 ==> word_zx (word_zx (word a:int64):int32):int64 = word a /\
                val(word a:int64) = a`)) (ASSUME (vsubst [q,`a:num`] `a < 2 EXP 31`))))])
      [`j:num`;`i:num`] THEN CONV_TAC WORD_BLAST;
    ASM_SIMP_TAC[]]);;

let ht_morigin = new_definition
 `ht_morigin named types nodes t save key <=>
    ?old. nodes (val(word_ushr (save:int64) 32)) old /\
          ht_lkey named types nodes key old /\ (ht_plain_local t ==> t = old)`;;

let HT_MORIGIN = prove
 (`!named types nodes i j t k v d.
    i < 2 EXP 31 /\ j < 2 EXP 31 /\ nodes i t /\ ht_lkey named types nodes k t ==>
    ht_morigin named types nodes (ht_close v d t) (ht_mslot j i) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_morigin] THEN
  EXISTS_TAC `t:ht_local` THEN ASM_SIMP_TAC[HT_MSLOT;HT_PLAIN_CLOSE]);;

let HT_MORIGIN_EXTEND = prove
 (`!named types nodes t save key ns.
    ht_morigin named types nodes t save key /\ (!i x. nodes i x ==> ns i x)
    ==> ht_morigin named types ns t save key`,
  REWRITE_TAC[ht_morigin] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `old:ht_local` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC HT_LKEY_EXTEND THEN MAP_EVERY EXISTS_TAC
    [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`] THEN
  ASM_REWRITE_TAC[]);;

let HT_MORIGIN_COMPARE = prove
 (`!named types nodes t save key k.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_morigin named types nodes t save key /\ ht_lkey named types nodes k t
    ==> if k = key then nodes (val(word_ushr save 32)) t else ~ht_direct_key named t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_morigin] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[HT_LKEY_DECODE];
    REWRITE_TAC[ht_direct_key] THEN ASM_MESON_TAC[HT_LKEY_ENCODE]]);;
