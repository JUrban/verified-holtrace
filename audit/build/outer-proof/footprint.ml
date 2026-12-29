(* The layout is a map from names of any type to byte ranges. Only
   names in the supplied finite list take part in the separation check.
   Regions need not be aligned. All addresses are modulo 2^64. *)
needs "../outer-proof/preserve.ml";;

let ht_agrees = new_definition
 `ht_agrees regions s t <=>
    !a n i k. MEM (a,n) regions /\ i+k <= n ==>
        read (memory :> bytes(word_add a (word i),k)) t =
        read (memory :> bytes(word_add a (word i),k)) s`;;

let ht_footprint = new_definition
 `ht_footprint regions P <=> !s t. ht_agrees regions s t /\ P s ==> P t`;;

let HT_FOOTPRINT_EQ = prove
 (`!rs P s t. ht_footprint rs P /\ ht_agrees rs s t ==> (P s <=> P t)`,
  REWRITE_TAC[ht_footprint] THEN
  MESON_TAC[prove(`!rs s t. ht_agrees rs s t ==> ht_agrees rs t s`,
                  REWRITE_TAC[ht_agrees] THEN MESON_TAC[])]);;

let HT_FOOTPRINT_AND = prove
 (`!rs qs P Q. ht_footprint rs P /\ ht_footprint qs Q ==>
               ht_footprint (APPEND rs qs) (\s. P s /\ Q s)`,
  REWRITE_TAC[ht_footprint;ht_agrees;MEM_APPEND] THEN MESON_TAC[]);;

let HT_AGREE_WORDS = prove
 (`!rs a n s t. MEM (a,n) rs /\ ht_agrees rs s t ==> ht_same_words (a,n) s t`,
  REWRITE_TAC[ht_agrees;ht_same_words;bytes64;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_FRAME_SUBRANGE = prove
 (`!writes:(int64#num)list. !a n i k.
     ALL (nonoverlapping (a,n)) writes /\ i+k <= n ==>
     ALL (nonoverlapping (word_add a (word i),k)) writes`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_FRAME_AGREE = prove
 (`!rs ws s t. ht_protected ws s t /\ ALLPAIRS nonoverlapping rs ws ==>
               ht_agrees rs s t`,
  REWRITE_TAC[ht_agrees;ht_protected;GSYM ALLPAIRS_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HT_FRAME_SUBRANGE THEN
  EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[GSYM ALL_MEM]);;

let HT_FRAME = prove
 (`!rs ws P s t. ht_footprint rs P /\ ht_protected ws s t /\
                   ALLPAIRS nonoverlapping rs ws /\ P s ==> P t`,
  REWRITE_TAC[ht_footprint] THEN MESON_TAC[HT_FRAME_AGREE]);;

let HT_PAIRWISE_BY_NAME = prove
 (`!regions:A->int64#num. !names.
     PAIRWISE nonoverlapping (MAP regions names) ==>
     !i j. MEM i names /\ MEM j names /\ ~(i = j) ==>
           nonoverlapping (regions i) (regions j)`,
  GEN_TAC THEN REWRITE_TAC[PAIRWISE_MAP] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE;GSYM ALL_MEM;MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun h -> FIRST_X_ASSUM (ASSUME_TAC o C MP h))) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[];ASM_SIMP_TAC[];
    MATCH_MP_TAC (prove(`!x y:int64#num. nonoverlapping x y ==> nonoverlapping y x`,
                       REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM])) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let HT_NAMED_FRAME = prove
 (`!regions:A->int64#num. !names rs ws P s t.
    PAIRWISE nonoverlapping (MAP regions names) /\
    ALL (\r. MEM r names) rs /\ ALL (\w. MEM w names) ws /\
    ALLPAIRS (\r w. ~(r = w)) rs ws /\
    ht_footprint (MAP regions rs) P /\
    ht_protected (MAP regions ws) s t /\ P s ==> P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
    [`MAP (regions:A->int64#num) rs`;`MAP (regions:A->int64#num) ws`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALLPAIRS_MAP;GSYM ALLPAIRS_MEM] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_PAIRWISE_BY_NAME) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALLPAIRS_MEM;GSYM ALL_MEM]) THEN ASM_MESON_TAC[]);;

let HT_NAMED_ENSURES = prove
 (`!regions:A->int64#num. !names rs ws P pre post frame.
    PAIRWISE nonoverlapping (MAP regions names) /\
    ALL (\r. MEM r names) rs /\ ALL (\w. MEM w names) ws /\
    ALLPAIRS (\r w. ~(r = w)) rs ws /\
    ht_footprint (MAP regions rs) P /\
    (!s t. frame s t ==> ht_protected (MAP regions ws) s t) /\
    ensures x86 pre post frame ==>
    ensures x86 (\s. pre s /\ P s) (\s. post s /\ P s) frame`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_NAMED_FRAME THEN
  MAP_EVERY EXISTS_TAC
    [`regions:A->int64#num`;`names:A list`;`rs:A list`;`ws:A list`;`s:x86state`] THEN
  ASM_SIMP_TAC[]);;

let HT_AGREE_RANGES = prove
 (`!rs s t. ht_agrees rs s t ==> ALL (\r. ht_same_words r s t) rs`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM] THEN MESON_TAC[HT_AGREE_WORDS]);;

let HT_BYTES_FOOTPRINT = prove
 (`!pc code. ht_footprint [(pc,LENGTH code)] (\s. bytes_loaded s pc code)`,
  REWRITE_TAC[ht_footprint;ht_agrees;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`pc:int64`;`LENGTH(code:byte list)`;`0`;`LENGTH(code:byte list)`]) MP_TAC) THEN
  REWRITE_TAC[MEM;WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN MESON_TAC[]);;

let HT_WORD_FOOTPRINT = prove
 (`!a x. ht_footprint [(a,8)] (\s. read (memory :> bytes64 a) s = x)`,
  REWRITE_TAC[ht_footprint] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPEC `0` o REWRITE_RULE[ALL;ht_same_words] o MATCH_MP HT_AGREE_RANGES) MP_TAC) THEN
  REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN MESON_TAC[]);;
