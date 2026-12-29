(* The operator directory reads each row and the exact name slice it
   points at. Different names and rows may share read-only storage. *)
needs "../outer-proof/tylookup.ml";;
needs "../outer-proof/footprint.ml";;

let ht_catalog = new_recursive_definition list_RECURSION
 `(ht_catalog rs prior p [] s <=> T) /\
  (ht_catalog rs prior p (CONS d ds) s <=>
    MEM (p,32) rs /\ ht_op_row prior p d s /\
    MEM (read (memory :> bytes64 p) s,
         val(read (memory :> bytes64 (word_add p (word 8))) s)) rs /\
    ht_catalog rs prior (word_add p (word 32)) ds s)`;;

let HT_CATALOG_STORE = prove
 (`!ds rs prior p s. ht_catalog rs prior p ds s ==> ht_op_store prior p ds s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_catalog;ht_op_store] THEN ASM_MESON_TAC[]);;

let HT_CATALOG_WORDS = prove
 (`!rs p s t. MEM (p,32) rs /\ ht_agrees rs s t ==>
    read (memory :> bytes64 p) t = read (memory :> bytes64 p) s /\
    read (memory :> bytes64 (word_add p (word 8))) t =
      read (memory :> bytes64 (word_add p (word 8))) s /\
    read (memory :> bytes64 (word_add p (word 16))) t =
      read (memory :> bytes64 (word_add p (word 16))) s /\
    read (memory :> bytes64 (word_add p (word 24))) t =
      read (memory :> bytes64 (word_add p (word 24))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
   let w = REWRITE_RULE[ht_same_words] (MATCH_MP HT_AGREE_WORDS h) in
   MAP_EVERY (MP_TAC o C SPEC w) [`0`;`8`;`16`;`24`]) THEN
  REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let HT_AGREE_INPUT = prove
 (`!rs a bs s t. MEM (a,LENGTH bs) rs /\ ht_agrees rs s t /\ ht_input s a bs
                ==> ht_input t a bs`,
  REWRITE_TAC[ht_agrees;ht_input;bytelist;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`a:int64`;`LENGTH(bs:byte list)`;`0`;`LENGTH(bs:byte list)`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL;WORD_ADD_0] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CATALOG_FOOTPRINT = prove
 (`!ds rs prior p. ht_footprint rs (ht_catalog rs prior p ds)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_footprint;ht_catalog;FORALL_PAIR_THM;ht_op_row] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`rs:(int64#num)list`;`p:int64`;`s:x86state`;`t:x86state`] HT_CATALOG_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:int64`;`bs:byte list`;`j:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AGREE_INPUT THEN MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`s:x86state`] THEN
    UNDISCH_TAC `MEM (read (memory :> bytes64 p) s,
       val(read (memory :> bytes64 (word_add p (word 8))) s)) rs` THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];
    UNDISCH_TAC `MEM (read (memory :> bytes64 p) s,
       val(read (memory :> bytes64 (word_add p (word 8))) s)) rs` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]);;
