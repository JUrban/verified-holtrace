(* The cache gives a partial bijection between projected terms and the
   32-bit keys. Extend both directions by choice only in the proof. *)
needs "../outer-proof/unique_loop.ml";;

let HT_PARTIAL_CODES = prove
 (`!r:A->B->bool. (!a b i j. r a i /\ r b j ==> (a = b <=> i = j))
     ==> ?f g. !a i. r a i ==> f a = i /\ g i = a`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\a:A. @i:B. r a i` THEN EXISTS_TAC `\i:B. @a:A. r a i` THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `r (a:A) (@j:B. r a j)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `i:B` THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]];
    SUBGOAL_THEN `r (@b:A. r b i) (i:B)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]]);;

let ht_nodrop = new_definition
 `ht_nodrop:int64 = word_neg (word 2)`;;

let ht_active = new_definition
 `ht_active (f:ht_local->int64) g x <=> g(f x) = x /\ ~(f x = ht_nodrop)`;;

let ht_encoded = new_definition
 `ht_encoded nodes cache m f g <=>
    !i t. nodes i t ==>
      word_zx (read (bytes32 (word_add cache (word(4*i)))) m) = f (ht_localize t []) /\
      ht_active f g (ht_localize t [])`;;

let ht_encoded_spec =
 `!ctx nodes s. ht_complete ctx nodes s ==>
     ?cache f g. read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
         ht_encoded nodes cache (read memory s) f g`;;


let HT_ENCODED = prove
 (ht_encoded_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_complete;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  EXISTS_TAC `cache:int64` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\a k. ?i t. nodes i t /\ ht_localize t [] = a /\
       word_zx (read (bytes32 (word_add cache (word(4*i)))) (read memory s)) = (k:int64)`
       HT_PARTIAL_CODES) THEN BETA_TAC THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `t:term` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `w:term` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `ht_localize t [] = a` THEN UNDISCH_TAC `ht_localize w [] = b` THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM (fun th -> if is_forall(concl th) then MP_TAC (SPECL
     [`u:num`;`v:num`;`t:term`;`w:term`] th) else failwith "complete") THEN
    ASM_REWRITE_TAC[HT_LOCAL_ACONV] THEN
    REPEAT(FIRST_X_ASSUM (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[GSYM VAL_EQ;HT_WEAVE_ZX] THEN REWRITE_TAC[VAL_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:ht_local->int64`
    (X_CHOOSE_THEN `g:int64->ht_local` (LABEL_TAC "codes"))) THEN
  MAP_EVERY EXISTS_TAC [`f:ht_local->int64`;`g:int64->ht_local`] THEN
  REWRITE_TAC[ht_encoded;ht_active] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "codes" (MP_TAC o SPECL [`ht_localize t []`;
    `word_zx (read (bytes32 (word_add cache (word(4*i)))) (read memory s)):int64`]) THEN
  ANTS_TAC THENL [MAP_EVERY EXISTS_TAC [`i:num`;`t:term`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_nodrop] THEN
  MATCH_ACCEPT_TAC (prove (`!k:int32. ~((word_zx k:int64) = word_neg (word 2))`,
     GEN_TAC THEN MP_TAC(ISPEC `k:int32` VAL_BOUND) THEN REWRITE_TAC[GSYM VAL_EQ;
        HT_WEAVE_ZX;DIMINDEX_32] THEN CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC)));;

let ht_hcodes = new_definition
 `ht_hcodes (f:ht_local->int64) h = MAP f (ht_local_list h)`;;

let ht_omit_code = new_recursive_definition option_RECURSION
 `(ht_omit_code (f:ht_local->int64) NONE = ht_nodrop) /\
  (ht_omit_code f (SOME x) = f x)`;;

let ht_omit_code_valid = new_recursive_definition option_RECURSION
 `(ht_omit_code_valid f g NONE <=> T) /\
  (ht_omit_code_valid f g (SOME x) <=> ht_active f g x)`;;

let HT_HCODES_DISTINCT = prove
 (`!f h. PAIRWISE (\x y. ~(x = y)) (ht_hcodes f h)
    ==> PAIRWISE (\x y. ~(x = y)) (ht_local_list h)`,
  REWRITE_TAC[ht_hcodes;PAIRWISE_MAP] THEN
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`ht_local_list h`,`l:ht_local list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[PAIRWISE;GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let ht_hcodes_image_spec =
 `!d f g h.
    ALL (ht_active f g) (ht_local_list h) /\ ht_omit_code_valid f g d ==>
    IMAGE g (set_of_list (ht_hcodes f h) DELETE (ht_omit_code f d)) =
      ht_omit d (ht_image h)`;;


let HT_HCODES_IMAGE = prove
 (ht_hcodes_image_spec,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_omit_code_valid;ht_omit_code;ht_hcodes;ht_omit;ht_image;
    GSYM ALL_MEM;ht_active;EXTENSION;IN_IMAGE;IN_DELETE;IN_SET_OF_LIST;MEM_MAP] THEN
  MESON_TAC[]);;

let HT_HCODES_FULL = prove
 (`!f g h. ALL (ht_active f g) (ht_local_list h)
         ==> IMAGE g (set_of_list (ht_hcodes f h)) = ht_image h`,
  REWRITE_TAC[ht_image;ht_hcodes;GSYM ALL_MEM;ht_active;EXTENSION;IN_IMAGE;
              IN_SET_OF_LIST;MEM_MAP] THEN MESON_TAC[]);;

let ht_hcodes_emit_spec =
 `!f g a b h p d e q.
     ALL (ht_active f g) (ht_local_list a) /\ ALL (ht_active f g) (ht_local_list b) /\
     ALL (ht_active f g) (ht_local_list h) /\ ht_omit_code_valid f g d /\
     ht_omit_code_valid f g e /\
     ht_weave_ok (ht_omit_code f d) (ht_omit_code f e)
          (ht_hcodes f a) (ht_hcodes f b) (ht_hcodes f h) /\
     PAIRWISE (\x y. ~(x = y)) (ht_hcodes f h) /\
     ALL (\t. ht_wt t /\ typeof t = Bool) h /\
     ht_wt p /\ typeof p = Bool /\ q = ht_localize p [] ==>
     ht_emit_claim h p (ht_omit d (ht_image a) UNION ht_omit e (ht_image b)) q`;;

let HT_HCODES_EMIT = prove
 (ht_hcodes_emit_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_weave_ok;ht_emit_claim;ALL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_HCODES_DISTINCT THEN EXISTS_TAC `f:ht_local->int64` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:ht_local->int64`;`g:int64->ht_local`;`h:term list`] HT_HCODES_FULL) THEN
  ASM_SIMP_TAC[IMAGE_UNION;HT_HCODES_IMAGE]);;
