(* The alternative projection interner reserves one bit in the negative
   free-variable filter. Variables continue to set the same bits.
   This can introduce a false positive, but no false negative. *)
needs "../../proof/project_direct.ml";;
needs "../../proof/free_mask.ml";;

let ht_has_lam = new_recursive_definition ht_local_RECURSION
 `(ht_has_lam (HLeaf v) <=> F) /\
  (ht_has_lam (HEq ty) <=> F) /\
  (ht_has_lam (HSel ty) <=> F) /\
  (ht_has_lam (HApp x y) <=> ht_has_lam x \/ ht_has_lam y) /\
  (ht_has_lam (HLam ty body) <=> T)`;;

let ht_proj_mask = new_recursive_definition ht_local_RECURSION
 `(ht_proj_mask h (HLeaf v) = ht_ref_mask h v) /\
  (ht_proj_mask h (HEq ty) = word 0) /\
  (ht_proj_mask h (HSel ty) = word 0) /\
  (ht_proj_mask h (HApp x y) = word_or (ht_proj_mask h x) (ht_proj_mask h y)) /\
  (ht_proj_mask h (HLam ty body) = word_or (ht_proj_mask h body) (word(2 EXP 15)))`;;

let HT_PROJ_MASK_BIT = prove
 (`!t h n. bit n (ht_proj_mask h t) <=>
    bit n (ht_free_mask h t) \/ (n = 15 /\ ht_has_lam t)`,
  MATCH_MP_TAC ht_local_INDUCT THEN
  REWRITE_TAC[ht_proj_mask;ht_has_lam;ht_free_mask;BIT_WORD_OR_ALT;BIT_WORD_POW2;
              DIMINDEX_32;ARITH_RULE `15 < 32`] THEN MESON_TAC[]);;

let HT_PROJ_MASK_SKIP = prove
 (`!t h v k. ~bit (h v MOD 32) (ht_proj_mask h t)
     ==> ~ht_occurs t v /\ ht_close v k t = t`,
  REWRITE_TAC[HT_PROJ_MASK_BIT] THEN MESON_TAC[HT_MASK_SKIP]);;

let HT_PROJ_MASK_EXTEND = prove
 (`!t named named'.
    ht_codes named /\ ht_codes named' /\
    (!i x. named i x ==> named' i x) /\
    (!v. ht_occurs t v ==> ?i. named i v) ==>
    ht_proj_mask (ht_named_id named) t = ht_proj_mask (ht_named_id named') t`,
  REPEAT GEN_TAC THEN DISCH_THEN (ASSUME_TAC o MATCH_MP HT_MASK_EXTEND) THEN
  ASM_REWRITE_TAC[WORD_EQ_BITS_ALT;HT_PROJ_MASK_BIT]);;

let HT_PROJ_PLAIN = prove
 (`!t. ht_plain_local (ht_localize t []) <=> ~ht_has_lam (ht_localize t [])`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_find_ref;ht_plain_local;ht_has_lam;ht_local_ref_INJ;
              UNWIND_THM1;UNWIND_THM2] THEN MESON_TAC[]);;

let ht_direct_key = new_definition
 `ht_direct_key named x <=> ht_plain_local x /\ ~bit 15 (ht_proj_mask (ht_named_id named) x)`;;

let HT_DIRECT_BRANCH = prove
 (`!named t. ht_direct_key named (ht_localize t []) <=>
         ~bit 15 (ht_proj_mask (ht_named_id named) (ht_localize t []))`,
  REWRITE_TAC[ht_direct_key;HT_PROJ_PLAIN;HT_PROJ_MASK_BIT] THEN MESON_TAC[]);;

let HT_DIRECT_CHECK = prove
 (`!x v k named. ~(ht_close v k x = x) ==> ~ht_direct_key named (ht_close v k x)`,
  REWRITE_TAC[ht_direct_key] THEN MESON_TAC[HT_PLAIN_CLOSE]);;

let HT_DIRECT_REBASE = prove
 (`!hash bins named types nodes ks named' types' nodes'.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_codes named' /\ ht_codes types' /\ ht_codes nodes' /\
    (!i x. named i x ==> named' i x) /\ (!i x. types i x ==> types' i x) /\
    (!i x. nodes i x ==> nodes' i x) ==>
    ht_bucket (ht_direct_hash hash bins (ht_direct_key named') named' types' nodes') ks =
    ht_bucket (ht_direct_hash hash bins (ht_direct_key named) named types nodes) ks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_DIRECT_STABLE THEN
  ASM_REWRITE_TAC[ht_direct_key] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ht_proj_mask (ht_named_id named) x =
                ht_proj_mask (ht_named_id named') x` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_PROJ_MASK_EXTEND THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_LGRAPH_COVER];
    REWRITE_TAC[]]);;

let HT_DIRECT_NEW = prove
 (`!hash bins fast named types nodes ks nodes' k t.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_codes nodes' /\ (!i x. nodes i x ==> nodes' i x) /\ ht_lkey named types nodes k t ==>
    ht_bucket (ht_direct_hash hash bins fast named types nodes') (CONS k ks) =
    ht_bucket (ht_direct_hash hash bins fast named types nodes) (CONS k ks)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bucket (ht_direct_hash hash bins fast named types nodes') ks =
                ht_bucket (ht_direct_hash hash bins fast named types nodes) ks` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DIRECT_STABLE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_lkey named types nodes' k t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LKEY_EXTEND THEN MAP_EVERY EXISTS_TAC
      [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_graph]) THEN
  MAP_EVERY (fun ns -> MP_TAC (SPECL [`hash:int64->num`;`bins:num`;`fast:ht_local->bool`;
      `named:num->term->bool`;`types:num->type->bool`;ns;`k:int64`;`t:ht_local`] HT_DIRECT_SELECT))
      [`nodes:num->ht_local->bool`;`nodes':num->ht_local->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_REWRITE_TAC[HT_BUCKET_CONS]);;

let HT_DIRECT_RELINK = prove
 (`!f g cap base tbl bins ks s. ht_bucket f ks = ht_bucket g ks ==>
     (ht_dictionary f cap base tbl bins ks s <=> ht_dictionary g cap base tbl bins ks s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads]);;

let HT_PROJECT_APPEND = prove
 (`!hash bins named types nodes ks used k t cap base tbl s.
    (!l. hash l < bins) /\ ht_codes named /\ ht_codes types /\
    ht_graph (ht_lkey named types) nodes ks /\ ht_plain_prefix named nodes used /\
    named (SUC used) t /\ ht_lkey named types nodes k (ht_localize t []) /\
    ~bit 15 (ht_proj_mask (ht_named_id named) (ht_localize t [])) /\
    LENGTH ks < cap /\
    ht_dictionary (ht_direct_hash hash bins (ht_direct_key named) named types nodes)
        cap base tbl bins ks s /\
    read (memory :> bytes64 (word_add base (word(16*LENGTH ks)))) s = k /\
    read (memory :> bytes64 (word_add base (word(16*LENGTH ks+8)))) s = word 0
    ==> let ns = ht_add_graph nodes (SUC (LENGTH ks)) (ht_localize t []) in
        ht_graph (ht_lkey named types) ns (CONS k ks) /\
        ht_plain_prefix named ns (SUC used) /\
        ht_dictionary (ht_direct_hash hash bins (ht_direct_key named) named types ns)
          cap base tbl bins (CONS k ks) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM HT_DIRECT_BRANCH] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht_plain_local (ht_localize t [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_direct_key];ALL_TAC] THEN
  MP_TAC (SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`used:num`;`k:int64`;`t:term`] HT_PLAIN_DIRECT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~MEM (k:int64) ks` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_graph;HT_CANONICAL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (nodes:num->ht_local->bool) /\
    ht_codes (ht_add_graph nodes (SUC(LENGTH (ks:int64 list))) (ht_localize t []))`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ht_graph];ALL_TAC] THEN
  SUBGOAL_THEN `ht_bucket (ht_direct_hash hash bins (ht_direct_key named) named types
      (ht_add_graph nodes (SUC (LENGTH ks)) (ht_localize t []))) (CONS k ks) =
    ht_bucket (ht_direct_hash hash bins (ht_direct_key named) named types nodes) (CONS k ks)`
      ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DIRECT_NEW THEN EXISTS_TAC `ht_localize t []` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_add_graph] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`hash:int64->num`;`bins:num`;`ht_direct_key named`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`cap:num`;`base:int64`;`tbl:int64`;`k:int64`;
      `ht_localize t []`;`s:x86state`] HT_DIRECT_APPEND) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN
  ASM_REWRITE_TAC[]);;
