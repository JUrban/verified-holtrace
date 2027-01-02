(* A call may borrow uninitialized scratch space. It cannot change
   a graph or a program disjoint from all its write ranges. *)
needs "../../proof/bin_call.ml";;

let HT_BIN_OUTSIDE = prove
 (`!ws s t. ht_bin_preserve ws s t ==> ht_bin_outside ws s t`,
  REWRITE_TAC[ht_bin_preserve;ht_bin_outside;bytes32;bytes64;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BIN_CODE = prove
 (`!ws s t a code. ht_bin_preserve ws s t /\ ALL (nonoverlapping (a,LENGTH code)) ws /\
    bytes_loaded s a code ==> bytes_loaded t a code`,
  REWRITE_TAC[ht_bin_preserve;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* As in HT_FRAME_SUBRANGE, without loading the text checker's layout. *)
let HT_BIN_SUBRANGE = prove
 (`!ws:(int64#num)list. !a n i k.
     ALL (nonoverlapping (a,n)) ws /\ i+k <= n ==>
     ALL (nonoverlapping (word_add a (word i),k)) ws`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_BIN_ROW_SPACE = prove
 (`!nodes nt ws j.
    ALLPAIRS nonoverlapping [(nodes,2147483648);(nt,536870912)] ws /\
    val (j:int32) < 134217728
    ==> ALLPAIRS nonoverlapping
        [(ht_bin_index nt j,4);(ht_bin_slot nodes j 0,4);
         (ht_bin_slot nodes j 4,4);(ht_bin_slot nodes j 8,8)] ws`,
  REWRITE_TAC[ALLPAIRS;ht_bin_slot;ht_bin_index] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC HT_BIN_SUBRANGE THENL
   [EXISTS_TAC `536870912`; EXISTS_TAC `2147483648`;
    EXISTS_TAC `2147483648`; EXISTS_TAC `2147483648`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_BIN_GRAPH_FRAME = prove
 (`!nodes nt ws s t es bits table limit leaf n p g.
    ht_bin_preserve ws s t /\
    ALLPAIRS nonoverlapping [(nodes,2147483648);(nt,536870912)] ws /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s)
    ==> ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt t)`,
  REWRITE_TAC[ht_bin_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
  MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`ws:(int64#num)list`;`j:int32`] HT_BIN_ROW_SPACE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_BIN_LIVE];REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `ht_bin_live 1 n p j`))) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[ht_bin_rows;ht_bin_node] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;
