(* The reserved marker must exist in the internal graph. No type
   slot addressable by a trace may expose the marker's machine ID. *)
needs "../outer-proof/bcontract.ml";;
needs "../../proof/type_slots.ml";;

let ht_marker_hidden = new_definition
 `ht_marker_hidden ctx n i s <=>
    !j. j < n ==>
        ~(read (memory :> bytes64
          (word_add (read (memory :> bytes64 (word_add ctx (word 96))) s) (word(8*j)))) s = word i)`;;

let HT_NO_MARKER_ID = prove
 (`!names types ks i j ty.
    ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    types i Ind /\ types j ty /\ ~(ty = Ind) ==> ~(word j:int64 = word i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i <= LENGTH (ks:int64 list) /\ j <= LENGTH ks` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `i < 2 EXP 64 /\ j < 2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_graph;ht_codes]) THEN ASM_MESON_TAC[]);;

let HT_MARKER_HIDDEN = prove
 (`!layout prior old us vs ds i s.
    ht_space layout /\ ht_type_slots ds us /\ ht_known prior old layout us vs s /\ prior i Ind ==>
    ht_marker_hidden (FST layout) (LENGTH us) i s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known;ht_marker_hidden;FST] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MAP_EVERY (fun def ->
    FIRST_ASSUM (MP_TAC o CONV_RULE (REWR_CONV (SPEC_ALL def))) THEN STRIP_TAC)
    [ht_types_store;ht_type_fields;ht_dictionary] THEN
  SUBGOAL_THEN `ht_type_slot types (EL (LENGTH us - 1 - j) us)
    (read (memory :> bytes64 (word_add tb (word(8*j)))) s)`
    (X_CHOOSE_THEN `id:num` STRIP_ASSUME_TAC o REWRITE_RULE[ht_type_slot]) THENL
   [MATCH_MP_TAC HT_SLOT_READ THEN MAP_EVERY EXISTS_TAC [`us:type list`;`tys:int64 list`] THEN
    ASM_REWRITE_TAC[ht_slot];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_NO_MARKER_ID THEN MAP_EVERY EXISTS_TAC
    [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;`EL (LENGTH us - 1 - j) (us:type list)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`us:type list`;`LENGTH(us:type list) - 1 - j`] HT_TYPE_SLOTS_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;SIMP_TAC[]]);;

let HT_B_DIRECTORY_ADD = prove
 (`!ctx ds prior rs p i s j ty. ht_b_directory ctx ds prior rs p i s ==>
    ht_b_directory ctx ds (ht_add_graph prior j ty) rs p i s`,
  REWRITE_TAC[ht_b_directory] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ht_add_graph];MATCH_MP_TAC HT_B_CATALOG_MONO THEN
    EXISTS_TAC `prior:num->type->bool` THEN ASM_SIMP_TAC[ht_add_graph]]);;

let ht_b_proper_spec =
 `!layout prior old us vs ds a bs tbl arr n pc stack ra rs p i policy db names req.
    ht_b_layout layout a bs tbl arr n pc stack rs /\ ht_type_slots ds us /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (ht_b_ready layout prior old us vs ds a bs tbl arr n pc stack ra rs p i)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ?ty.
            ht_full_record policy (CONS 98 (MAP val bs)) (ds,us,vs,db,names,req) =
              SOME(ds,CONS ty us,vs,db,names,req) /\
            ht_type_slots ds (CONS ty us) /\
            ht_marker_hidden (FST layout) (LENGTH(CONS ty us)) i s /\
            ht_b_directory (FST layout) ds (ht_add_graph prior (val(read RAX s)) ty) rs p i s /\
            ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout (CONS ty us) vs s))
     (ht_b_frame layout stack arr n)`;;

let HT_B_PROPER = prove
 (ht_b_proper_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL HT_B_CONTRACT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN
  SUBGOAL_THEN `ht_type_slots ds (CONS ty us)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TYPE_SLOTS_APPEND THEN EXISTS_TAC `CONS 98 (MAP val (bs:byte list))` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_TYPE_SLOTS_RECORD;HT_B_DIRECTORY_ADD] THEN
  MATCH_MP_TAC HT_MARKER_HIDDEN THEN MAP_EVERY EXISTS_TAC
   [`ht_add_graph prior (val(read RAX t)) (ty:type)`;`old:num->term->bool`;`vs:term list`;`ds:ht_entry list`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_layout]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_directory]) THEN
  ASM_REWRITE_TAC[ht_add_graph]);;
