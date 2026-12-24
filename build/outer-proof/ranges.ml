(* The parser's interval of absolute term slots supplies the lists for
   both read-only hypothesis checks. *)
needs "../outer-proof/encoded.ml";;

let HT_FLAT_SLOT = prove
 (`!cells slots j s. ht_flat_slot slots (word_add cells (word(8*j))) (read memory s) =
      ht_claim_word cells slots j s`,
  REWRITE_TAC[ht_flat_slot;ht_claim_word;READ_COMPONENT_COMPOSE]);;

let HT_FLAT_CODE = prove
 (`!cells slots j nb tb mb names types nodes s cache f g t.
     ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
     ht_reference types nodes t (ht_claim_word cells slots j s)
     ==> ht_weave_word slots cache (word_add cells (word(8*j))) (read memory s) =
             f (ht_localize t []) /\
         ht_active f g (ht_localize t []) /\
         (ht_flat_type tb slots (word_add cells (word(8*j))) (read memory s) = word 0 ==>
              ht_wt t /\ typeof t = Bool)`,
  REWRITE_TAC[HT_WEAVE_KEY;HT_WEAVE_ID;ht_flat_type;HT_FLAT_SLOT;ht_encoded] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nodes (val (word_ushr (ht_claim_word cells slots j s) 32)) (t:term):bool` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GOAL_ROOT];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[HT_GOAL_BOOL_WORD]);;

let HT_FLAT_NEXT = WORD_RULE
 `word_add (word_add cells (word(8*start))) (word 8):int64 =
   word_add cells (word(8*(start+1)))`;;

let HT_FLAT_NE = prove
 (`!cells start n. start + SUC n < 2 EXP 61 ==>
     ~(word_add cells (word (8*start)):int64 = word_add cells (word(8*(start+SUC n))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word (8*start):int64 = word(8*(start+SUC n))` MP_TAC THENL
   [ASM_MESON_TAC[WORD_RULE `word_add c a:int64 = word_add c b ==> a = b`];REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `s + SUC n < 2 EXP 61 ==> 8 * (s + SUC n) < 2 EXP 64`] THEN
    SUBGOAL_THEN `8*start < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC]]);;

let ht_flat_range_spec =
 `!h cells slots start nb tb mb names types nodes s cache f g.
     ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
     start + LENGTH h < 2 EXP 61 /\
     (!j. j < LENGTH h ==> ht_reference types nodes (EL j h)
          (ht_claim_word cells slots (start+j) s)) ==>
     ht_weave_list slots cache (read memory s) (ht_hcodes f h)
         (word_add cells (word(8*start))) (word_add cells (word(8*(start+LENGTH h)))) /\
     ALL (ht_active f g) (ht_local_list h) /\
     (ht_bool_run (LENGTH (ht_hcodes f h)) tb slots (read memory s)
          (word_add cells (word(8*start))) ==> ALL (\t. ht_wt t /\ typeof t = Bool) h)`;;


let HT_FLAT_RANGE = prove
 (ht_flat_range_spec,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_hcodes;ht_local_list;MAP;LENGTH;ht_weave_list;ADD_CLAUSES;ALL];ALL_TAC] THEN
  FIRST_X_ASSUM (LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "refs")))) THEN
  MP_TAC(SPECL [`cells:int64`;`slots:int64`;`start:num`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `s:x86state`;`cache:int64`;`f:ht_local->int64`;`g:int64->ht_local`;`h:term`] HT_FLAT_CODE) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "refs" (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[LT_0;EL;HD;ADD_CLAUSES];
    STRIP_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`cells:int64`;`slots:int64`;`start+1`;
    `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`s:x86state`;`cache:int64`;`f:ht_local->int64`;`g:int64->ht_local`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(s + 1) + n = s + SUC n`] THEN GEN_TAC THEN
    REMOVE_THEN "refs" (MP_TAC o SPEC `SUC j`) THEN
    REWRITE_TAC[LT_SUC;EL;TL;ARITH_RULE `(s + 1) + n = s + SUC n`];ALL_TAC] THEN
  REWRITE_TAC[ht_hcodes;ht_local_list;MAP;ht_weave_list;ALL;LENGTH;ht_bool_run;
              HT_FLAT_NEXT;ARITH_RULE `(s + 1) + n = s + SUC n`] THEN
  ASM_SIMP_TAC[HT_FLAT_NE] THEN MESON_TAC[]);;

let ht_cell = new_definition
 `ht_cell cells j = word_add cells (word(8*j)):int64`;;

let ht_range = new_definition
 `ht_range cells ends slots cache tb types nodes m f g i h p u v <=>
    read (bytes64 (ht_cell ends i)) m = word u /\
    read (bytes64 (ht_cell ends (SUC i))) m = word(v+1) /\ v < 2 EXP 61 /\
    ht_reference types nodes p (ht_flat_slot slots (ht_cell cells v) m) /\
    ht_weave_word slots cache (ht_cell cells v) m = f (ht_localize p []) /\
    ht_active f g (ht_localize p []) /\
    ht_weave_list slots cache m (ht_hcodes f h) (ht_cell cells u) (ht_cell cells v) /\
    ALL (ht_active f g) (ht_local_list h) /\
    (ht_bool_run (LENGTH (ht_hcodes f h)) tb slots m (ht_cell cells u) ==>
         ALL (\t. ht_wt t /\ typeof t = Bool) h)`;;

let ht_range_spec =
 `!cells ends used tms db s slots types nodes ws i h p nb tb mb names cache f g.
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\
    LENGTH tms < 2 EXP 64 /\ ht_entries (ht_reference types nodes) tms ws /\
    ht_arena slots ws s /\ ht_slot db i (h,p) /\
    ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g
    ==> ?u v. ht_range cells ends slots cache tb types nodes (read memory s) f g i h p u v`;;


let HT_RANGE = prove
 (ht_range_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_ARCHIVE_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_boundary;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`start:num`;`start + LENGTH(h:term list)`] THEN
  MP_TAC(SPECL [`cells:int64`;`slots:int64`;`start + LENGTH(h:term list)`;
    `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`s:x86state`;`cache:int64`;`f:ht_local->int64`;`g:int64->ht_local`;
    `p:term`] HT_FLAT_CODE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HT_FLAT_RANGE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_range;ht_cell;HT_FLAT_SLOT;ADD_ASSOC] THEN ASM_ARITH_TAC);;
