(* The cache can append a binder-free projection without consulting the
   bucket table. The argument uses the order of the named prefix. *)
needs "../../proof/local_graph.ml";;

let ht_plain_local = new_recursive_definition ht_local_RECURSION
 `(ht_plain_local (HLeaf r) <=> ?t. r = HFree t) /\
  (ht_plain_local (HEq ty) <=> T) /\
  (ht_plain_local (HSel ty) <=> T) /\
  (ht_plain_local (HApp x y) <=> ht_plain_local x /\ ht_plain_local y) /\
  (ht_plain_local (HLam ty body) <=> F)`;;

let ht_local_source = new_recursive_definition ht_local_RECURSION
 `(ht_local_source (HLeaf r) = @t. r = HFree t) /\
  (ht_local_source (HEq ty) = Equal ty) /\
  (ht_local_source (HSel ty) = Select ty) /\
  (ht_local_source (HApp x y) = Comb (ht_local_source x) (ht_local_source y)) /\
  (ht_local_source (HLam ty body) = Equal ty)`;;

let HT_PLAIN_SOURCE = prove
 (`!t. ht_plain_local (ht_localize t []) ==> ht_local_source (ht_localize t []) = t`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_find_ref;ht_plain_local;ht_local_source;ht_local_ref_INJ;
    UNWIND_THM1;UNWIND_THM2] THEN SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let HT_PLAIN_CLOSE = prove
 (`!x v k. ht_plain_local (ht_close v k x) ==> ht_close v k x = x`,
  MATCH_MP_TAC ht_local_INDUCT THEN
  REWRITE_TAC[ht_plain_local;ht_close;ht_local_INJ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_close_ref] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_local_ref_DISTINCT];
    MESON_TAC[]]);;

let ht_plain_prefix = new_definition
 `ht_plain_prefix named (nodes:num->ht_local->bool) used <=>
    !i x. nodes i x /\ ht_plain_local x ==>
      ?j t. j <= used /\ named j t /\ x = ht_localize t []`;;

let HT_PLAIN_FRESH = prove
 (`!named types nodes ks used k t.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_plain_prefix named nodes used /\ named (SUC used) t /\
    ht_plain_local (ht_localize t []) /\ ht_lkey named types nodes k (ht_localize t []) ==>
    ~MEM k ks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(?i:num. nodes i (ht_localize t []))` MP_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`;`ht_localize t []`] o GEN_REWRITE_RULE I [ht_plain_prefix]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `t:term = t'` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_PLAIN_SOURCE];ALL_TAC] THEN
    SUBGOAL_THEN `SUC used = j` MP_TAC THENL [ASM_MESON_TAC[ht_codes];ASM_ARITH_TAC];
    MP_TAC(ISPECL [`ht_lkey named types`;`nodes:num->ht_local->bool`;`ks:int64 list`;
                   `k:int64`;`ht_localize t []`] HT_GRAPH_KEY) THEN
    ASM_SIMP_TAC[HT_LCODEC] THEN MESON_TAC[HT_RECORD_KEY]]);;

let HT_PLAIN_PREFIX_EMPTY = prove
 (`!named. ht_plain_prefix named (\i:num x:ht_local. F) 0`,
  REWRITE_TAC[ht_plain_prefix]);;

let HT_PLAIN_EXTEND = prove
 (`!named named' nodes used.
    ht_plain_prefix named nodes used /\ (!i x. named i x ==> named' i x)
    ==> ht_plain_prefix named' nodes used`,
  REWRITE_TAC[ht_plain_prefix] THEN MESON_TAC[]);;

let HT_PLAIN_PUBLISH = prove
 (`!named nodes used t j.
    ht_plain_prefix named nodes used /\ named (SUC used) t ==>
    ht_plain_prefix named (ht_add_graph nodes j (ht_localize t [])) (SUC used)`,
  REWRITE_TAC[ht_plain_prefix;ht_add_graph] THEN
  MESON_TAC[LE_SUC;LE_REFL;ARITH_RULE `j <= n ==> j <= SUC n`]);;

let HT_PLAIN_DIRECT = prove
 (`!named types nodes ks used k t.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_plain_prefix named nodes used /\ named (SUC used) t /\
    ht_plain_local (ht_localize t []) /\ ht_lkey named types nodes k (ht_localize t []) ==>
    ht_graph (ht_lkey named types)
       (ht_add_graph nodes (SUC(LENGTH ks)) (ht_localize t [])) (CONS k ks) /\
    ht_plain_prefix named (ht_add_graph nodes (SUC(LENGTH ks)) (ht_localize t [])) (SUC used)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> ASSUME_TAC(MATCH_MP HT_PLAIN_FRESH h) THEN
    STRIP_ASSUME_TAC h) THEN ASM_SIMP_TAC[HT_GRAPH_CONS;HT_LCODEC;HT_PLAIN_PUBLISH]);;

let HT_PLAIN_CLOSE_ADD = prove
 (`!named nodes used x v k j.
    ht_plain_prefix named nodes used /\ ~(ht_close v k x = x) ==>
    ht_plain_prefix named (ht_add_graph nodes j (ht_close v k x)) used`,
  REWRITE_TAC[ht_plain_prefix;ht_add_graph] THEN MESON_TAC[HT_PLAIN_CLOSE]);;

let HT_PLAIN_KEY_SAME = prove
 (`!named types nodes a b x y.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lkey named types nodes a x /\ ht_lkey named types nodes b y ==>
    (a = b <=> x = y)`,
  MESON_TAC[HT_LKEY_DECODE;HT_LKEY_ENCODE]);;

(* Model a skipped key as a singleton bucket beyond the physical
   table. Its key is stored at the next dense ID with a zero link.
   No physical head cell is read or written for such a bucket. *)
let ht_direct_hash = new_definition
 `ht_direct_hash (hash:int64->num) bins fast named types nodes k =
    if ?x. ht_lkey named types nodes k x /\ fast x
    then bins + val k else hash k`;;

let HT_DIRECT_SELECT = prove
 (`!hash bins fast named types nodes k x.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\ ht_lkey named types nodes k x ==>
    ht_direct_hash hash bins fast named types nodes k =
      if fast x then bins + val k else hash k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_direct_hash] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(?y. ht_lkey named types nodes k y /\ fast y) <=> fast x`
   SUBST1_TAC THENL [ASM_MESON_TAC[HT_LKEY_DECODE];REWRITE_TAC[]]);;

let HT_DIRECT_BUCKETS = prove
 (`!ks f g. (!k. MEM k ks ==> f k = g k) ==> ht_bucket f ks = ht_bucket g ks`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;FUN_EQ_THM;ht_bucket;ht_records;FILTER;SND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64->num`;`g:int64->num`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM;ht_bucket])] THEN
  GEN_TAC THEN ASM_SIMP_TAC[]);;

let HT_DIRECT_EMPTY = prove
 (`!ks hash bins fast named types nodes k.
    (!l. hash l < bins) /\ ~MEM k ks ==>
    ht_bucket (ht_direct_hash hash bins fast named types nodes) ks (bins + val k) = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ht_bucket;ht_records;FILTER;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_direct_hash]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[EQ_ADD_LCANCEL;VAL_EQ] THENL
     [ASM_MESON_TAC[];FIRST_X_ASSUM (MP_TAC o SPEC `h:int64`) THEN ARITH_TAC];
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ht_bucket]) THEN ASM_MESON_TAC[]]);;

let HT_DIRECT_APPEND = prove
 (`!hash bins fast named types nodes ks cap base tbl k t s.
    (!l. hash l < bins) /\ ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    ht_lkey named types nodes k t /\ fast t /\ ~MEM k ks /\ LENGTH ks < cap ==>
    (ht_dictionary (ht_direct_hash hash bins fast named types nodes) cap base tbl bins (CONS k ks) s <=>
     ht_dictionary (ht_direct_hash hash bins fast named types nodes) cap base tbl bins ks s /\
     read (memory :> bytes64 (word_add base (word(16*LENGTH ks)))) s = k /\
     read (memory :> bytes64 (word_add base (word(16*LENGTH ks+8)))) s = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hash:int64->num`;`bins:num`;`fast:ht_local->bool`;`named:num->term->bool`;
      `types:num->type->bool`;`nodes:num->ht_local->bool`;`k:int64`;`t:ht_local`] HT_DIRECT_SELECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) <= cap /\ SUC(LENGTH ks) <= cap` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d < bins ==>
     ht_bucket (ht_direct_hash hash bins fast named types nodes) (CONS k ks) d =
     ht_bucket (ht_direct_hash hash bins fast named types nodes) ks d` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[HT_BUCKET_CONS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_dictionary;HT_CANONICAL;LENGTH;HT_STORAGE_CONS;ht_heads;
               HT_DIRECT_EMPTY;ht_head;MULT_CLAUSES] THEN MESON_TAC[]);;

let HT_DIRECT_STABLE = prove
 (`!hash bins fast named types nodes ks fast' named' types' nodes'.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_codes named' /\ ht_codes types' /\ ht_codes nodes' /\
    (!i x. named i x ==> named' i x) /\ (!i x. types i x ==> types' i x) /\
    (!i x. nodes i x ==> nodes' i x) /\
    (!i x. nodes i x ==> (fast' x <=> fast x)) ==>
    ht_bucket (ht_direct_hash hash bins fast' named' types' nodes') ks =
    ht_bucket (ht_direct_hash hash bins fast named types nodes) ks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_graph] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_DIRECT_BUCKETS THEN X_GEN_TAC `k:int64` THEN
  REWRITE_TAC[GSYM HT_RECORD_KEY] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`k:int64`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:ht_local` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_lkey named' types' nodes' k x` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LKEY_EXTEND THEN MAP_EVERY EXISTS_TAC
      [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(fast':ht_local->bool) x <=> fast x` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `if (fast:ht_local->bool) x then bins + val(k:int64) else hash k` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [GSYM th]);
    CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC HT_DIRECT_SELECT THEN ASM_REWRITE_TAC[]);;
